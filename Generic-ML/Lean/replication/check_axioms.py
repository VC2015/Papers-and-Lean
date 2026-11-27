"""Check the kernel report and, when supplied, its complete declaration list."""
import re
import sys
from pathlib import Path

report = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
records = re.findall(
    r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    report, re.MULTILINE,
)
if not records:
    raise SystemExit("No kernel dependency records found")
if len(sys.argv) > 2:
    expected = re.findall(r"^#print axioms (\S+)\s*$", Path(sys.argv[2]).read_text(), re.MULTILINE)
    actual = [name for name, _ in records]
    if actual != expected:
        missing = sorted(set(expected) - set(actual))
        extra = sorted(set(actual) - set(expected))
        raise SystemExit(f"Kernel report differs from the declaration list. Missing {missing}. Extra {extra}. Check ordering and duplicates.")
found = {axiom.strip() for _, deps in records for axiom in deps.split(",") if axiom.strip()}
if found - allowed:
    raise SystemExit(f"Unexpected axiom dependencies: {sorted(found - allowed)}")
print(f"Checked {len(records)} declarations. Kernel dependencies: {', '.join(sorted(found))}")
