"""Use the product's checked memory, manager and refill modules in the Sail proof."""

import re


def refill_modules(product, out):
    """Return the import copies and corresponding original manifest inputs.

    The generated AXI controller and the Sail program logic both use a
    file named Memory.lean. Rename the product modules and their import
    paths, quoting the field meta for the newer parser. Keep every
    declaration, including all translated RTL, in its original namespace.
    Reuse the modules already supplied to the main Sail proof.
    """
    modules, sources = [], []
    shared = {"Data", "Load", "Permission", "RVFI"}
    seen = shared.copy()

    def add(name):
        if name in seen:
            return
        seen.add(name)
        path = product / f"{name}.lean"
        src = path.read_text()

        def renamed(match):
            dep = match[1]
            if dep == "Std" or dep in shared:
                return match[0]
            add(dep)
            return "import BR" + dep

        src = re.sub(r"^import (\w+)", renamed, src, flags=re.MULTILINE)
        # The Window field meta is a keyword in Lean 4.29. Quoting
        # preserves its name in the definition and structure literal.
        if name in ("Hazard", "ProbeClock"):
            src = re.sub(r"\bmeta\b", "«meta»", src)
        # Lean 4.29 flags some simp arguments used in the product's
        # Lean 4.19 proofs. Only suppress that cross-version lint.
        src = re.sub(
            r"^(namespace |noncomputable )",
            r"set_option linter.unusedSimpArgs false\n\1",
            src,
            count=1,
            flags=re.MULTILINE,
        )
        dest = out / f"BR{name}.lean"
        dest.write_text(src)
        modules.append(dest)
        sources.append(path)

    for root in ("Coherence", "Transit", "Refill", "Global", "Eviction"):
        add(root)
    return modules, sources
