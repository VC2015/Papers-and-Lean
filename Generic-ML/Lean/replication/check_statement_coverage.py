"""Match each numbered manuscript result to declarations in the two kernel audits."""
import re
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parents[1]
source = (root.parent / "GenericML.tex").read_text()
source = re.sub(r"(?<!\\)%[^\n]*", "", source)
statements = re.finditer(
    r"\\begin\{(theorem|lemma|proposition|corollary)\}(.*?)\\end\{\1\}",
    source, re.DOTALL,
)
labels = []
for statement in statements:
    label = re.search(r"\\label\{([^}]+)\}", statement[2])
    if label is None:
        raise SystemExit(f"Missing manuscript label for {statement[1]} at offset {statement.start()}")
    labels.append(label[1])

audited = set()
for package in ("lean", "lean-gaussian"):
    audit = (root / package / "CheckAxioms.lean").read_text()
    audited.update(re.findall(r"^#print axioms (\S+)\s*$", audit, re.MULTILINE))

mapped = []
for line in (root / "lean/STATEMENTS.md").read_text().splitlines():
    marker = re.search(r"<!-- tex: (.*?) -->", line)
    if marker is None:
        continue
    mapped.extend(label.strip() for label in marker[1].split(","))
    names = re.findall(r"`([^`]+)`", line.split("|")[2])
    if not names:
        raise SystemExit(f"No Lean declaration for {marker[1]}")
    prefix = ""
    for name in names:
        if "." in name:
            prefix = name.rsplit(".", 1)[0] + "."
        else:
            name = prefix + name
        if "GenericML." + name not in audited:
            raise SystemExit(f"{marker[1]} refers to a declaration missing from the audit: {name}")

if not labels or Counter(labels) != Counter(mapped) or len(set(labels)) != len(labels):
    missing = sorted((Counter(labels) - Counter(mapped)).elements())
    extra = sorted((Counter(mapped) - Counter(labels)).elements())
    raise SystemExit(f"Coverage mismatch. Missing {missing}. Extra {extra}. Check duplicate labels.")
print(f"Matched {len(labels)} numbered manuscript statements to audited Lean declarations.")
