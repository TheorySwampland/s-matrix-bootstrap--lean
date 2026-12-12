"""Point this checkout at an already built Mathlib of the pinned revision."""
import argparse
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('mathlib', type=Path)
args = parser.parse_args()
project = Path(__file__).resolve().parent.parent / 'output'
root = args.mathlib.expanduser().resolve(strict=True)
manifest = json.loads((project / 'lake-manifest.json').read_text())
if (project / 'lean-toolchain').read_text().strip() != (root / 'lean-toolchain').read_text().strip():
    raise SystemExit('Toolchain mismatch')

entries = []
for package in manifest['packages']:
    name = package['name']
    repo = root if name == 'mathlib' else root / '.lake' / 'packages' / name
    revision = subprocess.check_output(['git', '-C', repo, 'rev-parse', 'HEAD'], text=True).strip()
    if revision != package['rev']:
        raise SystemExit(f"{name} found {revision}, expected {package['rev']}")
    print(name, revision)
    entry = {k: package[k] for k in ('name', 'scope', 'inherited', 'configFile', 'manifestFile')}
    entries.append(entry | {'type': 'path', 'dir': str(repo)})
out = project / '.lake' / 'package-overrides.json'
data = {'schemaVersion': '1.2.0', 'packages': entries}
if out.exists() and json.loads(out.read_text()) != data:
    raise SystemExit(f'Existing overrides differ at {out}. No changes made.')
out.parent.mkdir(exist_ok=True)
if not out.exists():
    out.write_text(json.dumps(data, indent=2) + '\n')
print('Using', out)
