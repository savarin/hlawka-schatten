"""Regenerate one complete Uniform numeric-source family in disposable scratch.

Frozen exact witnesses are data; only the packaged own rendering rules execute.
The five authored large-sign proofs are not generated or replaced by full products.
This verifies source bytes, never Lean validity or mathematical soundness.
"""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import signal
import sys
import tempfile
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))


def sha(p):
    p = Path(p)
    assert not any(s.startswith('.env') for s in p.parts)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def safe(relative):
    p = Path(relative)
    assert not p.is_absolute() and '..' not in p.parts
    assert not any(s.startswith('.env') for s in p.parts)
    return p


def verify_package():
    expected = json.loads((HERE / 'integrity.json').read_text())['files']
    actual = {str(p.relative_to(HERE)): sha(p) for p in HERE.rglob('*')
              if p.is_file() and p.suffix in {'.py', '.json'}
              and not any(s.startswith('.env') or s == '__pycache__' for s in p.relative_to(HERE).parts)
              and p.name != 'integrity.json'}
    assert actual == expected, 'source/input/catalog integrity mismatch'
    return hashlib.sha256(json.dumps(actual, sort_keys=True).encode()).hexdigest()


def load(name):
    return json.loads((HERE / 'inputs' / name).read_text())


def render_job(job):
    from render import render_power_data, render_power_certificates, render_main_unsplit, render_pair_factors
    if job == 'powers':
        family = load('power-witnesses.json')
        files, cases = render_power_data(family, load('polynomial-proposals.json'))
        more = render_power_certificates(family, cases)
        assert not set(files) & set(more)
        files.update(more)
    elif job == 'main':
        from split_upcw import split_upcw
        files = render_main_unsplit(load('main-witnesses.json'))
        relative = Path('HlawkaSchatten/AboveExponent/Uniform/Certificates/Main/UpCw.lean')
        fresh_source = files.pop(relative)
        split = split_upcw(fresh_source)
        assert not set(files) & set(split)
        files.update(split)
    elif job == 'paired':
        files = render_pair_factors(load('pair-witnesses.json'))
    else:
        raise ValueError('not a numeric source family')
    assert len(files) == {'powers': 109, 'main': 67, 'paired': 17}[job]
    return {str(path): text for path, text in files.items()}


def run(root, job):
    identity = verify_package()
    catalog = json.loads((HERE / 'catalog.json').read_text())
    assert catalog['generated_sources'] == len(catalog['sources']) == 193
    assert set(catalog['jobs']) == {'powers', 'main', 'paired'}
    assert len({r['path'] for r in catalog['sources']}) == 193
    expected = {r['path']: r for r in catalog['sources'] if r['job'] == job}
    assert len(expected) == catalog['counts'][job]
    generated = render_job(job)
    assert set(generated) == set(expected), ('missing/extra/retired output', set(generated) ^ set(expected))
    results = []
    with tempfile.TemporaryDirectory(prefix='uniform-source-reproduction-') as temp:
        scratch = Path(temp)
        for name, text in sorted(generated.items()):
            relative = safe(name)
            assert relative.suffix == '.lean'
            path = scratch / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
            row = expected[name]
            assert path.stat().st_size == row['bytes'] and sha(path) == row['sha256'], name
            assert path.read_bytes() == (root / relative).read_bytes(), name
            results.append(dict(path=name, sha256=row['sha256'], bytes=row['bytes']))
    return dict(status='PASS', job=job, package_identity=identity, files=results,
                scope='Exact numeric-source byte reproduction only; not a Lean or mathematical verdict.')


def timeout(_signum, _frame):
    raise TimeoutError('internal source-reproduction deadline')


def main():
    if not __debug__:
        raise SystemExit("Checks require Python assertions. Disable -O, -OO and PYTHONOPTIMIZE.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, required=True)
    parser.add_argument('--job', choices=['powers', 'main', 'paired'], required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--seconds', type=int, default=540)
    args = parser.parse_args()
    assert 1 <= args.seconds <= 590
    assert args.source_root.is_dir() and not args.report.exists()
    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(args.seconds)
    start = time.monotonic()
    result = run(args.source_root.resolve(), args.job)
    result['wall_seconds'] = time.monotonic() - start
    from zoneinfo import ZoneInfo
    result['Pacific'] = datetime.datetime.now(ZoneInfo('America/Los_Angeles')).isoformat()
    args.report.parent.mkdir(parents=True, exist_ok=True)
    with args.report.open('x', encoding='utf8') as stream:
        json.dump(result, stream, indent=2)
        stream.write('\n')
    print(json.dumps(dict(status=result['status'], job=args.job, files=len(result['files']),
                          wall_seconds=result['wall_seconds'], report=str(args.report))))


if __name__ == '__main__':
    main()
