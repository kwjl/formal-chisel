//! Specialize the Lean no-alias theorem to the two negotiated inputs of
//! the tile's master crossbar. These source IDs are local to each tile.
use crate::{checked, tool};
use anyhow::{ensure, Context, Result};
use serde_json::Value;
use std::fs;
use std::process::Command;

const XBAR: &str = "tlMasterXbar.node";

fn number(value: &Value, key: &str) -> Result<u32> {
    value[key]
        .as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .with_context(|| format!("missing or invalid TileLink {key}"))
}

fn port(value: &Value) -> Result<(u32, u32)> {
    let count = number(value, "endSourceId")?;
    let width = number(value, "sourceBits")?;
    ensure!(
        count != 0 && width == (u32::BITS - (count - 1).leading_zeros()).max(1),
        "TileLink source count and width disagree"
    );
    Ok((count, width))
}

fn obligation(report: &Value) -> Result<String> {
    let boundary = &report["design"]["boundary"];
    let (limit, w) = port(boundary)?;
    let edges = boundary["edges"]
        .as_array()
        .context("missing TileLink edges")?;
    let mut inputs = [None; 2];
    let mut output = None;
    for edge in edges {
        let source = edge["source"].as_str().context("missing source node")?;
        let sink = edge["sink"].as_str().context("missing sink node")?;
        if sink == XBAR {
            let index = number(edge, "sinkPort")? as usize;
            ensure!(
                index < inputs.len() && inputs[index].is_none(),
                "unexpected or duplicate master crossbar input"
            );
            ensure!(
                source == ["dCacheTap", "buffer_2"][index] && number(edge, "sourcePort")? == 0,
                "unexpected master crossbar client"
            );
            let (n, _) = port(edge)?;
            let offset = number(edge, "sourceOffset")?;
            let end = offset
                .checked_add(n)
                .context("TileLink source interval overflow")?;
            ensure!(end <= limit, "TileLink source interval exceeds output");
            inputs[index] = Some((offset, n, end));
        }
        if source == XBAR {
            ensure!(
                output.is_none() && sink == "buffer" && number(edge, "sourcePort")? == 0,
                "unexpected or duplicate master crossbar output"
            );
            output = Some(port(edge)?);
        }
    }
    ensure!(
        output == Some((limit, w)),
        "master crossbar and boundary disagree"
    );
    let (a, n, end_a) = inputs[0].context("missing DCache crossbar input")?;
    let (b, m, end_b) = inputs[1].context("missing frontend crossbar input")?;
    ensure!(
        end_a <= b || end_b <= a,
        "overlapping TileLink source intervals"
    );
    ensure!(
        end_a.max(end_b) == limit,
        "inconsistent TileLink source limit"
    );
    // Only validated integers enter the generated Lean source.
    Ok(format!(
        "{}\ntheorem tilelink_ids (i : Fin {n}) (j : Fin {m}) :\n    BitVec.ofNat {w} ({a} + i.val) ≠ BitVec.ofNat {w} ({b} + j.val) :=\n  Diplomacy.disjoint (by decide) (by decide) (by decide) i j\n",
        include_str!("../formal/Diplomacy.lean")
    ))
}

pub fn verify(report: &Value) -> Result<String> {
    let proof = obligation(report)?;
    let work = tempfile::tempdir()?;
    let input = work.path().join("Diplomacy.lean");
    fs::write(&input, &proof)?;
    checked(
        Command::new(tool("lean", "lean")?)
            .arg("-DwarningAsError=true")
            .arg(input),
    )?;
    eprintln!("Lean checked negotiated TileLink source ID separation");
    Ok(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn report() -> Value {
        json!({"design": {"boundary": {"sourceBits":4,"endSourceId":9,"edges":[
            {"source":"buffer_2","sourcePort":0,"sink":XBAR,"sinkPort":1,
             "sourceOffset":8,"endSourceId":1,"sourceBits":1},
            {"source":"dCacheTap","sourcePort":0,"sink":XBAR,"sinkPort":0,
             "sourceOffset":0,"endSourceId":6,"sourceBits":3},
            {"source":XBAR,"sourcePort":0,"sink":"buffer","sinkPort":0,
             "sourceOffset":0,"endSourceId":9,"sourceBits":4}
        ]}}})
    }

    #[test]
    fn specializes_using_the_negotiated_ranges() {
        let mut r = report();
        let proof = obligation(&r).unwrap();
        assert!(proof.contains("tilelink_ids (i : Fin 6) (j : Fin 1)"));
        assert!(proof.contains("BitVec.ofNat 4 (8 + j.val)"));
        r["design"]["boundary"]["edges"][1]["endSourceId"] = json!(7);
        assert!(obligation(&r).unwrap().contains("(i : Fin 7)"));
    }

    #[test]
    fn rejects_malformed_ambiguous_and_overlapping_intervals() {
        assert!(obligation(&Value::Null).is_err());
        for (index, field, value) in [
            (0, "sourceOffset", json!(5)),
            (0, "sourceOffset", json!(u32::MAX)),
            (0, "sourceOffset", json!(-1)),
            (0, "sourceOffset", Value::Null),
            (0, "sinkPort", json!(0)),
            (1, "endSourceId", json!(0)),
            (1, "sourceBits", json!(2)),
            (1, "source", json!("extra")),
            (2, "sourceBits", json!(3)),
        ] {
            let mut r = report();
            r["design"]["boundary"]["edges"][index][field] = value;
            assert!(obligation(&r).is_err(), "{index} {field}");
        }
        for index in 0..3 {
            let mut r = report();
            let edges = r["design"]["boundary"]["edges"].as_array_mut().unwrap();
            let removed = edges.remove(index);
            assert!(obligation(&r).is_err());
            let mut r = report();
            r["design"]["boundary"]["edges"]
                .as_array_mut()
                .unwrap()
                .push(removed);
            assert!(obligation(&r).is_err());
        }
    }
}
