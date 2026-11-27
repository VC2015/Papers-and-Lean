"""Build every proof module and check its declarations for unexpected axioms."""
from pathlib import Path
import os
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
config = tomllib.loads(Path("lakefile.toml").read_text())
modules = config["lean_lib"][0]["roots"]
sources = {path.stem for path in ROOT.glob("*.lean")}
if set(modules) != sources:
    raise SystemExit(f"Module list differs from source files: {set(modules) ^ sources}")

subprocess.run(["lake", "build"], check=True)
imports = "\n".join(f"import {module}" for module in modules)
module_names = ", ".join(f"`{module}" for module in modules)
audit = r"""
import Lean
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let projectModules : Array Name := #[PROJECT_MODULES]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : CollectAxioms.State := {}
  for moduleName in projectModules do
    let some idx := env.header.moduleNames.idxOf? moduleName
      | throwError "Missing project module {moduleName}"
    let mut count := 0
    for decl in env.header.moduleData[idx]!.constNames do
      let (_, next) := ((CollectAxioms.collect decl).run env).run checked
      checked := next
      let unexpected := checked.axioms.filter fun n => !allowed.contains n
      unless unexpected.isEmpty do
        throwError "{decl} depends on unexpected axioms {unexpected}"
      if let some (.thmInfo _) := env.find? decl then
        count := count + 1

    logInfo m!"{moduleName}: checked {count} theorem declarations"
  logInfo m!"Transitive axioms across all project declarations: {checked.axioms}"
""".replace("PROJECT_MODULES", module_names)

with tempfile.TemporaryDirectory(prefix="dr-selection-audit-") as tmp:
    path = Path(tmp) / "Audit.lean"
    path.write_text(imports + "\n" + audit)
    subprocess.run(["lake", "env", "lean", str(path)], check=True)
