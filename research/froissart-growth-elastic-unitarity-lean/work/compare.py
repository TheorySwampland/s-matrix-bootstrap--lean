"""One stage of the Atlas 61 comparison using the pinned Lean tools.

Follow the split procedure used by Atlas 62. The list exported is the one
constructed by Lake/CLI/Check.lean in v4.37.0-rc1. Each invocation of this
script submits at most one process to the same queue as the module checks.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

unit = Path(__file__).resolve().parent.parent
project = unit / "output"
record = unit / "work" / "verification"
cache = unit / ".cache" / "compare"
namespace = "ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity"
target = namespace + ".exists_froissart_amplitude"
modules = {"challenge": "Challenge", "solution": "Froissart.Solution"}
legal = ["propext", "Quot.sound", "Classical.choice"]
cfg = json.loads((project / "comparator.json").read_text())
expected = {"challenge_module": modules["challenge"], "solution_module": modules["solution"],
            "theorem_names": [target], "permitted_axioms": legal}
if cfg != expected:
    raise SystemExit("Unexpected comparator configuration")

# The checked-in Lake code names these kernel roots in exactly this order.
roots = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", target, *legal,
         "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
         "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
         "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat",
         "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam", "outParam"]
queue = [sys.executable, str(unit / "work" / "check.py")]
source = unit / "input" / "atlas" / "Challenge.lean"
definition = project / "ResearchAtlas" / namespace.split(".")[-1] / "Definition.lean"
solution = project / "Froissart" / "Solution.lean"
build = project / ".lake" / "build" / "lib" / "lean"


def digest(path):
    with path.open("rb") as f:
        h = sha256()
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
        return h.hexdigest()


def declaration(path):
    text = path.read_bytes()
    start = text.index(b"theorem exists_froissart_amplitude :")
    return text[start:text.index(b":= by", start)]


def validate():
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.37.0-rc1":
        raise SystemExit("Unexpected toolchain")
    if digest(source) != "926898a8680fb3610888df1c2c7f3c1645453264cd9f2b4b85994c204e71dff5":
        raise SystemExit("The challenge differs from research-atlas-comparator@72201c4")
    if digest(definition) != "3716bf8158169aa813ed1ea9b17e4764f88d9032194f547780aaf32eac42b407":
        raise SystemExit("The definition differs from research-atlas-comparator@72201c4")
    if declaration(source) != declaration(solution):
        raise SystemExit("The statement text differs from the challenge")


def compile_challenge():
    # This is a separate root and never appears in the default library imports.
    args = ["-R", "../input/atlas", "-o", ".lake/build/lib/lean/Challenge.olean",
            "../input/atlas/Challenge.lean"]
    with (cache / "Challenge.log").open("wb") as stream:
        result = subprocess.run(queue + args, cwd=unit, stdout=stream, stderr=subprocess.STDOUT)
    log = (cache / "Challenge.log").read_bytes()
    print(log.decode(), end="")
    result.check_returncode()
    (record / "Challenge.log").write_bytes(log)


def paths(side):
    stem = side.capitalize()
    module = modules[side]
    obj = build.joinpath(*module.split(".")).with_suffix(".olean")
    return module, obj, cache / f"{stem}.ndjson", cache / f"{stem}.json"


def export(side):
    module, obj, path, meta = paths(side)
    src = source if side == "challenge" else solution
    if not obj.exists() or obj.stat().st_mtime_ns < src.stat().st_mtime_ns:
        raise SystemExit("Compile the selected module first")
    args = ["lake", "env", "leanexport", module, "--", *roots]
    part = path.with_suffix(".part")
    with part.open("wb") as stream, (cache / f"{side}.stderr").open("wb") as log:
        result = subprocess.run(queue + args, cwd=unit, stdout=stream, stderr=log)
    result.check_returncode()
    with part.open("rb") as stream:
        json.loads(stream.readline())
    part.replace(path)
    info = {"module": module, "file": path.name, "bytes": path.stat().st_size,
            "sha256": digest(path), "source_sha256": digest(src), "olean_sha256": digest(obj)}
    meta.write_text(json.dumps(info, indent=2) + "\n")
    print(json.dumps(info, indent=2))


def judge():
    args = ["lake", "comparator"]
    if sys.platform == "darwin":
        # No bwrap on macOS. Only use locally reviewed exports for this run.
        args.append("--inadvisably-no-sandbox")
    args.append("--json")
    exports = []
    for side, src in (("challenge", source), ("solution", solution)):
        module, obj, path, meta = paths(side)
        info = json.loads(meta.read_text())
        if (module != info["module"] or digest(path) != info["sha256"]
                or digest(src) != info["source_sha256"] or digest(obj) != info["olean_sha256"]):
            raise SystemExit(f"Changed input to the {side} export")
        exports.append(info)
        args += [f"--{side}-from-export", "../.cache/compare/" + path.name]
    with (cache / "Comparator.json").open("wb") as out, (cache / "judge.stderr").open("wb") as log:
        result = subprocess.run(queue + args, cwd=unit, stdout=out, stderr=log)
    print("Comparator exit status", result.returncode)
    raw = (cache / "Comparator.json").read_bytes()
    print(raw.decode(), end="")
    result.check_returncode()
    data = json.loads(raw)
    report = data["report"]
    if data["judgement"] != "accepted" or set(report["kernel_reports"]) != {"Lean default"}:
        raise SystemExit("Unexpected comparator judgement or kernel list")
    if any(report["config"].get(k) != v for k, v in cfg.items()) or report["config"].get("definition_names"):
        raise SystemExit("The reported configuration differs from the locked inputs")
    for step in (report["check_axioms"], report["compare_statements"], report["kernel_reports"]["Lean default"]):
        if step["judgement"] != "success":
            raise SystemExit(f"Failed step {step}")
    info = {"roots": roots, "exports": exports, "command": args, "statement_sha256": sha256(
        declaration(source)).hexdigest(), "definition_sha256": digest(definition)}
    (record / "Export.json").write_text(json.dumps(info, indent=2) + "\n")
    (record / "Comparator.json").write_bytes(raw)


if __name__ == "__main__":
    cache.mkdir(parents=True, exist_ok=True)
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["build-challenge", "challenge", "solution", "judge"])
    stage = parser.parse_args().stage
    validate()
    if stage == "build-challenge":
        compile_challenge()
    elif stage == "judge":
        judge()
    else:
        export(stage)
