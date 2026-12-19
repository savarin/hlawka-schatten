"""Regenerate ONE retained source job into scratch and compare every byte.

This does not compile Lean, check a mathematical inequality or certify the new
Uniform sources. All 38 retained jobs must run, alongside their separate checks.
"""
import argparse
import contextlib
import datetime
import hashlib
import io
import json
from pathlib import Path
import signal
import sys
import tempfile
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))


def sha(path):
    p = Path(path)
    assert not any(s.startswith('.env') for s in p.parts)
    return hashlib.sha256(p.read_bytes()).hexdigest()


def verify_integrity():
    expected = json.loads((HERE / 'integrity.json').read_text())['files']
    actual = {str(p.relative_to(HERE)): sha(p) for p in HERE.rglob('*')
              if p.is_file() and p.suffix in {'.py', '.json', '.gz'}
              and not any(s.startswith('.env') or s == '__pycache__' for s in p.relative_to(HERE).parts)
              and p.name != 'integrity.json'}
    assert actual == expected, 'source/input/catalog integrity mismatch'
    return hashlib.sha256(json.dumps(actual, sort_keys=True).encode()).hexdigest()


def emit(job, output):
    if job == 'main':
        from emit_main import emit as run
        run(output)
    elif job == 'misc':
        from families import emit_misc
        emit_misc(output)
    elif job == 'semantics':
        from emit_local_semantics import emit as run
        run(output)
    elif job.startswith('geometry:'):
        from families import emit_geometry
        _, family, cell = job.split(':')
        emit_geometry(output, family, int(cell))
    else:
        raise ValueError('not a retained job')


def check_job(root, job):
    identity = verify_integrity()
    catalog = json.loads((HERE / 'retained-catalog.json').read_text())
    assert catalog['job_count'] == len(set(catalog['jobs'])) == 38
    assert catalog['generated_files'] == len(catalog['sources']) == 155
    assert len({r['path'] for r in catalog['sources']}) == 155
    assert job in catalog['jobs']
    entries = [r for r in catalog['sources'] if r['job'] == job]
    expected = {r['path']: r for r in entries}
    assert entries and len(entries) == catalog['counts_by_job'][job]
    for name, row in expected.items():
        relative = Path(name)
        assert not relative.is_absolute() and '..' not in relative.parts and relative.suffix == '.lean'
        path = root / relative
        assert path.stat().st_size == row['bytes'] and sha(path) == row['sha256'], name
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='retained-source-reproduction-') as scratch:
        output = Path(scratch) / 'fresh'
        captured = io.StringIO()
        with contextlib.redirect_stdout(captured):
            emit(job, output)
        produced = {str(p.relative_to(output)) for p in output.rglob('*') if p.is_file()}
        assert produced == set(expected), ('missing/extra/retired emitted files', job, produced ^ set(expected))
        files = []
        for name, row in sorted(expected.items()):
            p = output / name
            assert p.stat().st_size == row['bytes'] and sha(p) == row['sha256'], name
            assert p.read_bytes() == (root / name).read_bytes(), name
            files.append(dict(path=name, sha256=row['sha256'], bytes=row['bytes']))
    return dict(status='PASS', job=job, package_identity=identity,
                wall_seconds=time.monotonic() - started, files=files,
                constructor_stdout=captured.getvalue(),
                scope='Exact retained-source byte reproduction only; not a Lean or mathematical verdict.')


def timeout(_signum, _frame):
    raise TimeoutError('internal source-job deadline')


def main():
    if not __debug__:
        raise SystemExit("Checks require Python assertions. Disable -O, -OO and PYTHONOPTIMIZE.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path, required=True)
    parser.add_argument('--job', required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--seconds', type=int, default=540)
    args = parser.parse_args()
    assert 1 <= args.seconds <= 590
    root = args.source_root.resolve()
    assert root.is_dir() and not args.report.exists()
    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(args.seconds)
    result = check_job(root, args.job)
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
