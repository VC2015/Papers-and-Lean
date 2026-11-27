#!/usr/bin/env bash
# Run from lean/ or lean-gaussian/. Lake resolves the committed manifest.
set -euo pipefail
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake env true

# The two pinned versions of the mathlib cache accept module names and fetch
# their transitive imports. Include the imports of the upstream probability
# modules reached by the Gaussian proofs.
imports=$(python3 - <<'PY'
from pathlib import Path
import re

upstream = Path(".lake/packages/ProbabilityApproximation")
pending = list(Path.cwd().glob("*.lean")) + list(Path.cwd().glob("GenericML*/**/*.lean"))
header = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)", re.M)
seen = set()
mathlib = set()
while pending:
    source = pending.pop()
    if source in seen:
        continue
    seen.add(source)
    for module in header.findall(source.read_text()):
        library = module.split(".", 1)[0]
        if library == "Mathlib":
            mathlib.add(module)
        elif library == "ProbabilityApproximation":
            pending.append(upstream / (module.replace(".", "/") + ".lean"))
if not mathlib:
    raise SystemExit("No mathlib imports found in this Lean project.")
print("\n".join(sorted(mathlib)))
PY
)
mapfile -t modules <<< "$imports"
lake exe cache get "${modules[@]}"
