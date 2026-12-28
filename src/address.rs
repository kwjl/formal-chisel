//! Check the address part of manager selection, independently of the
//! operation and transfer-size checks on TileLink requests.
use anyhow::{ensure, Context, Result};
use serde_json::Value;

fn number(field: &Value) -> Result<u32> {
    field
        .as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .context("missing or invalid TileLink address parameter")
}

pub fn obligation(boundary: &Value) -> Result<String> {
    let width = number(&boundary["addressBits"])?;
    ensure!(
        (1..=32).contains(&width),
        "unsupported TileLink address width"
    );
    let regions = boundary["regions"]
        .as_array()
        .context("missing TileLink address regions")?;
    ensure!(regions.len() == 2, "expected two TileLink address regions");
    let region = |kind: &str| -> Result<(u32, u32)> {
        let r = regions
            .iter()
            .find(|r| r["kind"] == kind)
            .with_context(|| format!("missing {kind} TileLink address region"))?;
        let base = number(&r["base"])?;
        let mask = number(&r["mask"])?;
        ensure!(base & mask == 0, "misaligned TileLink address set");
        ensure!(
            u64::from(base | mask) < 1_u64 << width,
            "TileLink address truncation"
        );
        Ok((base, mask))
    };
    let (cached, cached_mask) = region("TRACKED")?;
    let (io, io_mask) = region("UNCACHED")?;
    // legalAccess and legalRelease in cache_units.cpp use the XOR of the
    // negotiated bases as AddressDecoder's discriminator. Validate their
    // two-region specialization before rendering any literals into Lean.
    let decode = cached ^ io;
    let all = u32::MAX >> (32 - width);
    ensure!(
        decode.is_power_of_two() && cached_mask == all ^ decode && io_mask == cached_mask,
        "overlapping or incomplete TileLink address map"
    );

    Ok(format!(
        r#"
namespace Diplomacy

/-- AddressSet membership, with ones in the mask indicating ignored bits. -/
def addressMatch {{w : Nat}} (a base mask : BitVec w) : Prop :=
  ((a ^^^ base) &&& ~~~mask) = 0

/-- The fast manager test after widening the unsigned XOR to a signed value. -/
def fastMatch {{w : Nat}} (a base decode : BitVec w) : Prop :=
  ((a ^^^ base).zeroExtend (w + 1) &&& decode.zeroExtend (w + 1)) = 0

theorem tilelink_regions (a : BitVec {width}) :
    (addressMatch a {cached} {cached_mask} ↔ ¬ addressMatch a {io} {io_mask}) ∧
    (fastMatch a {cached} {decode} ↔ addressMatch a {cached} {cached_mask}) ∧
    (fastMatch a {io} {decode} ↔ addressMatch a {io} {io_mask}) := by
  unfold addressMatch fastMatch
  bv_decide

end Diplomacy
"#
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn boundary() -> Value {
        json!({"addressBits": 32, "regions": [
            {"kind": "TRACKED", "base": 0x8000_0000_u32, "mask": 0x7fff_ffff},
            {"kind": "UNCACHED", "base": 0, "mask": 0x7fff_ffff}
        ]})
    }

    #[test]
    fn checks_fast_decoder_against_both_address_sets() {
        let mut b = boundary();
        let proof = obligation(&b).unwrap();
        assert!(proof.contains("addressMatch a 2147483648 2147483647"));
        assert!(proof.contains("fastMatch a 0 2147483648"));
        b["regions"].as_array_mut().unwrap().reverse();
        assert_eq!(proof, obligation(&b).unwrap());
        b["addressBits"] = json!(16);
        b["regions"][0]["mask"] = json!(32767);
        b["regions"][1]["mask"] = json!(32767);
        b["regions"][1]["base"] = json!(32768);
        assert!(obligation(&b)
            .unwrap()
            .contains("tilelink_regions (a : BitVec 16)"));
    }

    #[test]
    fn incomplete_duplicate_and_truncated_maps_are_rejected() {
        for (key, val) in [
            ("kind", json!("TRACKED")),
            ("base", json!(0x8000_0000_u32)),
            ("base", json!(-1)),
            ("base", json!(1_u64 << 32)),
            ("mask", json!(0x3fff_ffff)),
            ("mask", Value::Null),
        ] {
            let mut b = boundary();
            b["regions"][1][key] = val;
            assert!(obligation(&b).is_err(), "{key}");
        }
        for width in [0, 31, 33] {
            let mut b = boundary();
            b["addressBits"] = json!(width);
            assert!(obligation(&b).is_err());
        }
        let mut b = boundary();
        b["regions"].as_array_mut().unwrap().pop();
        assert!(obligation(&b).is_err());
    }
}
