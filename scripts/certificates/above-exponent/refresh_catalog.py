#!/usr/bin/env python3
"""Refresh source-only manifests after a reviewed corner-source integration.

This updates hashes and inventory; it never runs a generator, Lean or a checker.
The retained job ownership and the original catalog's endpoint scope are kept.
"""
import hashlib
import json
from pathlib import Path
import re
import signal

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RETAINED = HERE / 'retained'


def safe(path):
    assert not any(part.startswith('.env') for part in path.parts)
    return path


def digest(path):
    data = safe(path).read_bytes()
    return dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())


def save(path, value):
    safe(path).write_text(json.dumps(value, indent=2) + '\n')


def listed(root):
    return sorted(p for p in root.rglob('*') if p.is_file() and
                  not any(x.startswith('.env') or x == '__pycache__' for x in p.relative_to(root).parts))


def main():
    if not __debug__:
        raise SystemExit("Checks require Python assertions. Disable -O, -OO and PYTHONOPTIMIZE.")
    signal.alarm(120)
    catalog = json.loads((HERE / 'source-catalog.json').read_text())
    retained = json.loads((RETAINED / 'retained-catalog.json').read_text())
    assert not list((ROOT / 'HlawkaSchatten/AboveExponent/Checks/MainGeometryFinal').glob('*.lean'))
    rows = []
    pattern = r'HlawkaSchatten/AboveExponent/Checks/Main(Low|Floor|Peak)Hulls/Cell(\d{3})\.lean'
    for old in retained['sources']:
        name = old['path']
        if '/MainGeometryFinal/' in name:
            continue
        row = dict(old, **digest(ROOT / name))
        match = re.fullmatch(pattern, name)
        if match:
            family = {'Low':'low', 'Floor':'floor', 'Peak':'peaks'}[match[1]]
            row['job'] = f'geometry:{family}:{int(match[2])}'
            row['family'] = 'integer-corner-hull'
            row.pop('git_blob', None)
            row.pop('initial_byte_evidence', None)
        rows.append(row)
    rows.sort(key=lambda r:r['path'])
    counts = {job:sum(row['job'] == job for row in rows) for job in retained['jobs']}
    assert len(rows) == 155 and all(counts.values()) and len(counts) == 38
    assert all(n == 1 for job,n in counts.items() if job.startswith('geometry:'))
    retained.update(status='Corner-wrapper source map; exact reproduction is a separate check',
                    generated_files=len(rows), counts_by_job=counts, sources=rows)
    save(RETAINED / 'retained-catalog.json', retained)
    integrity = {str(p.relative_to(RETAINED)):digest(p)['sha256'] for p in listed(RETAINED)
                 if p.suffix in {'.py','.json','.gz'} and p.name != 'integrity.json'}
    save(RETAINED / 'integrity.json', dict(files=integrity))
    generated = {}
    for package, filename in [('retained','retained-catalog.json'),
                              ('uniform','catalog.json'),('below-split','catalog.json')]:
        for row in json.loads((HERE / package / filename).read_text())['sources']:
            name = row['path']
            assert name not in generated
            generated[name] = package + ':' + (row['job'] if package != 'below-split' else 'all157')
            assert digest(ROOT / name) == {k:row[k] for k in ['bytes','sha256']}
    old_names = {r['path'] for r in catalog['sources']}
    external = {p for p in old_names if not p.startswith('HlawkaSchatten/AboveExponent/')}
    names = external | {str(p.relative_to(ROOT)) for p in
                        (ROOT / 'HlawkaSchatten/AboveExponent').rglob('*.lean')
                        if not any(x.startswith('.env') for x in p.relative_to(ROOT).parts)}
    assert set(generated) <= names and len(generated) == 505
    sources = []
    for name in sorted(names):
        row = dict(path=name, **digest(ROOT / name), kind='generated' if name in generated else 'authored')
        if name in generated:
            row['job'] = generated[name]
        sources.append(row)
    tools = [dict(path=str(p.relative_to(HERE)), **digest(p)) for p in listed(HERE)
             if p != HERE / 'source-catalog.json']
    catalog.update(layout='integer-corner-hulls', sources=sources, tools=tools,
                   counts=dict(sources=len(sources), generated=len(generated),
                               authored=len(sources)-len(generated), tools=len(tools)))
    save(HERE / 'source-catalog.json', catalog)
    print(json.dumps(catalog['counts'], sort_keys=True))


if __name__ == '__main__':
    main()
