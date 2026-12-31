"""Check the module boundaries of the library with the Python standard library."""
from pathlib import Path
import json
import re
import sys

root = Path(__file__).resolve().parents[2]
families = ("ErgodicTheory", "Flows")
modules = {
    ".".join(p.relative_to(root).with_suffix("").parts): p
    for family in families
    for p in [root / (family + ".lean"), *(root / family).rglob("*.lean")]
}
imports = {}
errors = []
for name, file in modules.items():
    text = file.read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = re.sub(r"--.*", "", code)
    imports[name] = re.findall(r"^(?:(?:public|private|meta) )*import\s+([\w.]+)", code, re.M)
    if re.search(r"\b(?:axiom|sorry|sorryAx|admit|unsafe|native_decide|implemented_by)\b", code, re.M):
        errors.append(f"{file.name} contains an unchecked declaration or proof")
    if name.startswith("ErgodicTheory"):
        allowed = {"Mathlib", "ErgodicTheory"}
    elif name.startswith("Flows.Ergodic"):
        allowed = {"Mathlib", "ErgodicTheory", "Flows.Ergodic", "TauCeti"}
    elif name.startswith("Flows.Framework"):
        allowed = {"Mathlib", "ErgodicTheory", "Flows.Framework"}
    elif name.startswith("Flows.Anosov"):
        allowed = {"Mathlib", "ErgodicTheory", "Flows.Framework", "Flows.Anosov", "TauCeti"}
    elif name.startswith("Flows.Billiards3D"):
        allowed = {"Mathlib", "ErgodicTheory", "Flows.Framework", "Flows.Billiards3D", "Billiard3D", "Flows.Ergodic"}
    else:
        allowed = {"Flows", "ErgodicTheory"}
    for child in imports[name]:
        if not any(child == a or child.startswith(a + ".") for a in allowed):
            errors.append(f"{name} imports {child} across a component boundary")
        if child.split(".")[0] in families and child not in modules:
            errors.append(f"{name} imports missing module {child}")

seen = set()
stack = list(families)
while stack:
    mod = stack.pop()
    if mod not in seen:
        seen.add(mod)
        stack.extend(imports.get(mod, []))
for mod in modules.keys() - seen:
    errors.append(f"{mod} is absent from the entry modules")

for package in ("ErgodicTheory", "Framework"):
    manifest = root / "packages" / package / "lake-manifest.json"
    for dep in json.loads(manifest.read_text())["packages"]:
        if dep["name"] in {"TauCeti", "Billiard3D"}:
            errors.append(f"{package} depends on {dep['name']}")
if errors:
    sys.exit("\n".join(sorted(errors)))
print(f"Checked the imports of {len(modules)} Lean modules.")
