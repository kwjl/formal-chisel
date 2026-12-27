use formal_chisel::{
    cluster,
    core::{elaborate, Config},
    dsl::Module,
};
use std::{env, fs, path::PathBuf, process::Command};

#[test]
fn expression_sharing_preserves_width_and_operand_order() {
    let m = Module::new("Data");
    let a = m.input("a", 8);
    let b = m.input("b", 8);
    let sum = m.add(a, b);
    let size = m.node_count();
    assert_eq!(sum.width(), 8);
    assert_eq!(m.add(b, a), sum);
    assert_eq!(m.bits(sum, 7, 0), sum);
    assert_eq!(m.zext(sum, 8), sum);
    assert_eq!(m.mux(m.reset(), sum, sum), sum);
    assert_eq!(m.node_count(), size);
    assert_ne!(m.sub(a, b), m.sub(b, a));
    assert_ne!(m.sext(a, 16), m.zext(a, 16));
    assert_eq!(m.cat(a, b).width(), 16);
    assert_eq!(m.slt(a, b).width(), 1);
    assert_eq!(m.shl(a, m.bits(b, 2, 0)).width(), 8);
    assert_eq!(m.firrtl().matches("bits(add(a, b), 7, 0)").count(), 1);
}

#[test]
fn register_and_property_share_the_reset_inclusive_driver() {
    let m = Module::new("State");
    let q = m.reg("q", 8);
    let data = m.input("data", 8);
    let next = m.next(q, data);
    let zero = m.lit(8, 0);
    assert_eq!(next, m.mux(m.reset(), zero, data));
    m.output("result", q);
    let expected = m.mux(m.not(m.reset()), data, zero);
    m.prove("sample", m.eq(next, expected), &[data]);
    let fir = m.firrtl();
    assert!(fir.contains("input clock : Clock"));
    assert!(fir.contains("reg q : UInt<8>, clock"));
    assert!(fir.contains("mux(reset, UInt<8>(0), data)"));
    assert!(fir.contains("connect result, q"));
    assert!(fir.contains("not(reset), \"sample\") : sample"));
    let lean = m.lean();
    assert!(lean.contains("theorem sample"));
    assert!(lean.contains("-- reset"));
    assert!(!lean.contains("-- q"));
}

#[test]
#[should_panic(expected = "cannot connect signals across modules")]
fn rejects_foreign_signals_even_with_identical_names() {
    let a = Module::new("Same");
    let b = Module::new("Same");
    a.eq(a.reset(), b.reset());
}

#[test]
#[should_panic(expected = "invalid or repeated driver")]
fn rejects_duplicate_drivers() {
    let m = Module::new("TwoDrivers");
    let q = m.reg("q", 1);
    m.next(q, m.reset());
    m.next(q, q);
}

#[test]
#[should_panic(expected = "undriven register")]
fn rejects_floating_registers() {
    let m = Module::new("Floating");
    m.reg("empty", 1);
    m.firrtl();
}

#[test]
#[should_panic(expected = "duplicate name")]
fn rejects_reused_port_names() {
    let m = Module::new("Duplicate");
    m.output("clock", m.reset());
}

#[test]
#[should_panic(expected = "literal too wide")]
fn rejects_truncated_literals() {
    Module::new("Overflow").lit(3, 8);
}

#[test]
#[should_panic(expected = "out of range")]
fn rejects_invalid_slice() {
    let m = Module::new("Slice");
    m.bits(m.input("data", 8), 8, 1);
}

#[test]
#[should_panic(expected = "width mismatch")]
fn rejects_implicit_extension() {
    let m = Module::new("Widths");
    m.add(m.lit(8, 0), m.lit(16, 0));
}

#[test]
#[should_panic(expected = "mux selector must be one bit")]
fn rejects_multibit_condition_before_simplifying_mux() {
    let m = Module::new("Selector");
    m.mux(m.input("bad", 2), m.reset(), m.reset());
}

#[test]
#[should_panic]
fn rejects_multibit_propositions() {
    let m = Module::new("Predicate");
    m.prove("bad", m.input("word", 8), &[]);
}

#[test]
fn configuration_limits() {
    for (rob, issue) in [(0, 1), (2, 1), (6, 1), (512, 1), (4, 0), (4, 5), (16, 9)] {
        let cfg = Config { rob, issue };
        assert!(cfg.validate().is_err(), "{cfg:?}");
    }
    for (rob, issue) in [(4, 1), (4, 4), (16, 3), (256, 8)] {
        Config { rob, issue }.validate().unwrap();
    }
}

#[test]
fn core_depth_and_issue_width_reach_rtl_and_obligations() {
    for (rob, issue) in [(4, 1), (16, 3), (256, 8)] {
        let m = elaborate(Config { rob, issue });
        let fir = m.firrtl();
        let lean = m.lean();
        assert!(fir.contains(&format!("reg head : UInt<{}>", rob.ilog2())));
        assert!(fir.contains(&format!("reg count : UInt<{}>", rob.ilog2() + 1)));
        assert!(fir.contains(&format!("reg s{}_valid :", rob - 1)));
        assert!(!fir.contains(&format!("reg s{rob}_valid :")));
        assert!(!fir.contains("reg x0 :"));
        assert!(fir.contains(&format!("output issue_valid : UInt<{issue}>")));
        assert!(fir.contains(&format!("output issue_pc : UInt<{}>", 64 * issue)));
        let check = |name: &str| {
            assert!(fir.contains(&format!("\"{name}\") : {name}")));
            assert!(lean.contains(&format!("theorem {name}\n")));
        };
        check("rob_guards_and_induction");
        check("precise_memory");
        for i in 0..issue {
            check(&format!("lane{i}_priority"));
            if i > 0 {
                check(&format!("lane{i}_distinct"));
            }
        }
        let wrapper = cluster::wrapper(&m.ports(), 3);
        assert_eq!(wrapper.matches("Core hart").count(), 3);
        assert_eq!(wrapper.matches(".clock(clock), .reset(reset)").count(), 3);
        assert!(wrapper.contains(&format!("output wire [{}:0] h2_issue_pc", 64 * issue - 1)));
        assert!(wrapper.contains(".mem_rdata(h2_mem_rdata)"));
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn lean_accepts_a_wrap_guard_and_refutes_its_removal() {
    let local = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(".tools/lean/bin/lean");
    let lean = env::var_os("LEAN").map(PathBuf::from).unwrap_or_else(|| {
        if local.is_file() {
            local
        } else {
            "lean".into()
        }
    });
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("Increment.lean");
    for guard in [true, false] {
        let m = Module::new("Increment");
        let value = m.bits(m.input("payload", 8), 3, 0);
        let grows = m.lt(value, m.add(value, m.lit(4, 1)));
        let claim = if guard {
            m.or(grows, m.eq(value, m.lit(4, 15)))
        } else {
            grows
        };
        m.prove("increment", claim, &[value]);
        let proof = m.lean();
        assert!(proof.contains("-- arbitrary cut point"));
        assert!(!proof.contains("-- payload"));
        fs::write(&path, proof).unwrap();
        let result = Command::new(&lean)
            .arg("-DwarningAsError=true")
            .arg(&path)
            .output()
            .unwrap();
        let diagnostics = format!(
            "{}{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr),
        );
        assert_eq!(result.status.success(), guard, "{diagnostics}");
        if !guard {
            assert!(diagnostics.contains("counterexample"), "{diagnostics}");
            assert!(diagnostics.contains("15#4"), "{diagnostics}");
        }
    }
}
