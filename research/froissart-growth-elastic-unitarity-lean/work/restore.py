"""Stage the locked comparison project without any build products or overrides.

Run from a private copy of this research unit. This only copies local sources
to a new directory under .cache. It neither fetches nor compiles dependencies.
"""
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from tempfile import mkdtemp
import json

import compare

compare.validate()
unit = Path(__file__).resolve().parents[1]
output = unit / "output"
cache = unit / ".cache"
cache.mkdir(exist_ok=True)
target = Path(mkdtemp(prefix="standalone-", dir=cache))
hash_file = unit / "work" / "verification" / "Source.sha256"
sources = {}
for line in hash_file.read_text().splitlines():
    hex_digest, rel = line.split(maxsplit=1)
    if not (output / rel).resolve().is_relative_to(output) or not rel.endswith(".lean"):
        raise SystemExit("Unexpected relative path " + rel)
    sources[rel] = hex_digest


def stage(src, dest, expected=None):
    dest.parent.mkdir(parents=True, exist_ok=True)
    copyfile(src, dest)
    if expected and sha256(dest.read_bytes()).hexdigest() != expected:
        raise SystemExit("Unexpected content in " + str(dest))


for filename, expected in sources.items():
    stage(output / filename, target / filename, expected)
for file in ["lean-toolchain", "lake-manifest.json", "comparator.json"]:
    stage(output / file, target / file)
for src in sorted((output / "vendor").iterdir()):
    if src.is_file():
        stage(src, target / "vendor" / src.name)
stage(hash_file, target / "Source.sha256")
stage(compare.source, target / "comparison" / "Challenge.lean", compare.digest(compare.source))
stage(unit / "work" / "verification" / "Target.lean", target / "Target.lean")
src = (output / "lakefile.toml").read_text()
old = 'srcDir = "../input/atlas"'
if src.count(old) != 1:
    raise SystemExit("Check the local challenge source root")
(target / "lakefile.toml").write_text(src.replace(old, 'srcDir = "comparison"'))
if json.loads((target / "comparator.json").read_text()) != compare.expected:
    raise SystemExit("Unexpected comparator configuration")
print(target)
