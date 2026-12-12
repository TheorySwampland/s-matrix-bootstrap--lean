"""Read-only comparison of the recorded inputs, sources and Lean reports.

No build or kernel is started. Pass --exports to also read the large local
cache files from this run. In a fresh checkout use the default invocation.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
import compare

parser = ArgumentParser(description=__doc__)
parser.add_argument("--exports", action="store_true")
args = parser.parse_args()
unit = Path(__file__).resolve().parents[1]
out = unit / "output"
record = unit / "work" / "verification"


def check(ok, where):
    if not ok:
        raise SystemExit("Mismatch in " + str(where))


compare.validate()
inputs = (record / "Input.sha256").read_text().splitlines()
for entry in inputs:
    expected, name = entry.split(maxsplit=1)
    check(compare.digest(unit / name) == expected, name)
print("Pinned input files", len(inputs))
manifest = json.loads((out / "lake-manifest.json").read_text())
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
check(mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8", "Mathlib")
data = json.loads((record / "Export.json").read_text())
check(data["roots"] == compare.roots, "export roots")
check(data["definition_sha256"] == compare.digest(compare.definition), "definition hash")
check(data["statement_sha256"] == sha256(compare.declaration(compare.source)).hexdigest(),
      "statement hash")
check(len(data["exports"]) == 2, "number of exports")
for name, src, side in (("Challenge", compare.source, "challenge"),
                        ("Froissart.Solution", compare.solution, "solution")):
    exp = next(e for e in data["exports"] if e["module"] == name)
    check(exp["source_sha256"] == compare.digest(src), name)
    if args.exports:
        _, obj, path, _ = compare.paths(side)
        check(obj.exists() and compare.digest(obj) == exp["olean_sha256"], obj)
        check(path.exists() and exp["file"] == path.name and path.stat().st_size == exp["bytes"]
              and exp["sha256"] == compare.digest(path), path)
    print(name, exp["bytes"], exp["sha256"])

project = subprocess.check_output([sys.executable, str(unit / "work/source.py"), "--hash"])
check(project == (record / "Source.sha256").read_bytes(), "public source closure")
paths = {line.split(maxsplit=1)[1] for line in project.decode().splitlines()}
actual = {str(f.relative_to(out)) for d in ("Froissart", "ResearchAtlas", "TauCeti")
          for f in (out / d).rglob("*.lean")} | {"Froissart.lean"}
check(paths == actual, "Lean modules in the public source tree")
solution = subprocess.check_output([sys.executable, str(unit / "work/source.py"), "--order",
                                    "--module", "Froissart.Solution"])
check(set(solution.decode().splitlines()) == paths - {"Froissart.lean"}, "solution closure")
with (record / "Build.tsv").open() as f:
    success = {row["source_relative_to_output"] for row in csv.DictReader(f, delimiter="\t")
               if row["exit"] == "0"}
shared = paths - success
check(len(shared) == 27 and all(s.startswith("TauCeti/") for s in shared), "shared cache count")
print("Local Lean files", len(paths), "shared TauCeti cache hits", len(shared))

seen = Counter()
for file in sorted(record.glob("*.lean")):
    log = file.with_suffix(".log")
    txt = log.read_text()
    check(not re.search(r"(?m): error(?:\(|:)", txt), log)
    check("../work/verification/" + file.name in success, file)
    hits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", txt)
    check(len(hits) == len(re.findall(r"(?m)^#print axioms ", file.read_text())), log)
    for decl, ax in hits:
        check({t.strip() for t in ax.split(",")} == set(compare.legal), decl)
        seen[decl] += 1
check(seen[compare.target] >= 2, "target audit")
print("Axiom queries", sum(seen.values()), "distinct declarations", len(seen))

result = json.loads((record / "Comparator.json").read_text())
report = result["report"]
check(result["judgement"] == "accepted", "judgement")
check(all(report["config"][k] == v for k, v in compare.expected.items()), "comparator configuration")
check(not report["config"].get("definition_names"), "definition holes")
check(set(report["kernel_reports"]) == {"Lean default"}, "kernel list")
for step in ("compare_statements", "check_axioms"):
    check(report[step]["judgement"] == "success", step)
check(report["kernel_reports"]["Lean default"]["judgement"] == "success", "Lean kernel")
for step in ("resolve_dependencies", "build_challenge", "export_challenge",
             "build_solution", "export_solution"):
    check(report[step]["judgement"] == "skipped", step)
with (record / "Compare.tsv").open() as f:
    steps = list(csv.DictReader(f, delimiter="\t"))
check(len(steps) == 4 and all(step["exit"] == "0" for step in steps), "split comparison")
check(steps[-1]["checker_arguments"].split() == data["command"], "comparison command")
for mod in compare.modules.values():
    export = next(r for r in steps if r["stage"] == "export " + mod)
    check(export["checker_arguments"].split() == ["lake", "env", "leanexport", mod, "--",
                                                   *compare.roots], mod)
print(compare.target, result["judgement"], "sandboxed", result["sandboxed"])
print("Read-only check of recorded evidence complete")
