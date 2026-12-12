"""Check source identity and print the local import closure. No compilation.

Run from the unit with uv run --no-project work/source.py. The optional
--hash argument prints a sha256sum-compatible list relative to output/.
With --module, restrict counts and the build order to one or more roots.
"""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
output = root / 'output'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--hash', action='store_true')
parser.add_argument('--order', action='store_true')
parser.add_argument('--module', action='append', metavar='Froissart.NAME')
args = parser.parse_args()
expected = '3716bf8158169aa813ed1ea9b17e4764f88d9032194f547780aaf32eac42b407'
atlas = 'ResearchAtlas.Atlas0061FroissartGrowthElasticUnitarity.Definition'
toolchain = 'leanprover/lean4:v4.37.0-rc1'
port = {'Heine', 'ScalarSeminorm', 'ScalarSum', 'BoundaryParametric',
        'CauchyExtension', 'Ellipse', 'EllipseProjection', 'RatePositive', 'BoundarySeed',
        'EllipseContinuation', 'SeedGaussianReal', 'SeedLevy'}
imports = re.compile(r'^(?:public\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
compiled = {}
visiting = set()
counts = Counter()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def match(path, wanted):
    if not path.is_file() or digest(path) != wanted:
        raise SystemExit(f'Source identity mismatch at {path.name}')


def visit(name):
    if name in compiled:
        return
    if name in visiting:
        raise SystemExit(f'Import cycle at {name}')
    visiting.add(name)
    path = output / (name.replace('.', '/') + '.lean')
    if not path.is_file():
        raise SystemExit(f'Missing local module {name}')
    text = path.read_text()
    for dep in imports.findall(text):
        prefix = dep.split('.')[0]
        if prefix == 'ResearchAtlas' and dep != atlas:
            raise SystemExit(f'Unexpected Atlas dependency {dep}')
        if prefix in ('Froissart', 'ResearchAtlas', 'TauCeti'):
            visit(dep)
        elif prefix not in ('Mathlib', 'Batteries', 'Std', 'Lean', 'Init', 'Qq', 'Aesop'):
            raise SystemExit(f'Unhandled dependency {dep}')
    visiting.remove(name)
    compiled[name] = path
    if name == 'Froissart':
        return
    family = name.split('.')[0]
    counts[family + '.files'] += 1
    counts[family + '.lines'] += len(text.splitlines())
    if family == 'Froissart' and path.stem in port:
        counts['adaptation.lines'] += len(text.splitlines())


match(root / 'input' / 'atlas' / 'Definition.lean', expected)
match(output / (atlas.replace('.', '/') + '.lean'), expected)
if (output / 'lean-toolchain').read_text().strip() != toolchain:
    raise SystemExit('Unexpected toolchain')
pinned = set()
for line in (output / 'vendor' / 'TauCeti.sha256').read_text().splitlines():
    hash_, filename = line.split(maxsplit=1)
    match(output / filename, hash_)
    pinned.add(output / filename)
for mod in args.module or ['Froissart']:
    if not re.fullmatch(r'Froissart(?:\.\w+)*', mod):
        raise SystemExit('Select a module in Froissart')
    visit(mod)
if any(p not in pinned for n, p in compiled.items() if n.startswith('TauCeti.')):
    raise SystemExit('Missing vendor hash')
if args.hash:
    for path in sorted(compiled.values()):
        print(digest(path), '  ', path.relative_to(output), sep='')
elif args.order:
    for path in compiled.values():
        print(path.relative_to(output))
else:
    print('Definition SHA-256', expected)
    for key in sorted(counts):
        print(key, counts[key])
    print('Froissart.lines less whole adaptation files',
          counts['Froissart.lines'] - counts['adaptation.lines'])
    if not args.module:
        print('Outside the public import closure')
        for path in sorted(set((output / 'Froissart').rglob('*.lean')) - set(compiled.values())):
            print(path.relative_to(output))
