//! The property is both a FIRRTL assertion and a statement about next state.
use formal_chisel::dsl::Module;
use std::fs;

fn main() -> std::io::Result<()> {
    let m = Module::new("SaturatingCounter");
    let enable = m.input("enable", 1);
    let count = m.reg("count", 8);
    let full = m.eq(count, m.lit(8, 255));
    let tick = m.and(enable, m.not(full));
    let next = m.next(count, m.add(count, m.zext(tick, 8)));
    m.output("value", count);
    m.prove("monotone", m.or(m.reset(), m.not(m.lt(next, count))), &[]);

    fs::create_dir_all("build/example")?;
    fs::write("build/example/Counter.fir", m.firrtl())?;
    fs::write("build/example/Counter.lean", m.lean())
}
