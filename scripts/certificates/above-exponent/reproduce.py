#!/usr/bin/env python3
"""Check the complete source catalog and reproduce one exact source family.

The comparison is source-only. It does not compile Lean or check its mathematics.
Invoke separate jobs serially; the complete job list is available with --list.
"""
import argparse
import contextlib
import datetime
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import signal
import sys
import time

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True


def safe(path):
    p = Path(path)
    assert not any(s.startswith('.env') for s in p.parts)
    return p


def relative(path):
    p = safe(path)
    assert not p.is_absolute() and '..' not in p.parts
    return p


def digest(path):
    data = safe(path).read_bytes()
    return dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())


def files_under(root):
    return {str(p.relative_to(root)): p for p in root.rglob('*')
            if not any(s.startswith('.env') or s == '__pycache__'
                       for s in p.relative_to(root).parts) and p.is_file()}


def available_jobs():
    retained = json.loads((HERE / 'retained/retained-catalog.json').read_text())
    assert len(set(retained['jobs'])) == retained['job_count'] == 38
    return ['retained:' + j for j in retained['jobs']] + [
        'uniform:powers', 'uniform:main', 'uniform:paired', 'below-split:all157']


def verify_catalog(root):
    catalog_path = HERE / 'source-catalog.json'
    catalog = json.loads(catalog_path.read_text())
    assert catalog['format_version'] == 1
    rows = catalog['sources']
    expected = {r['path']: r for r in rows}
    assert len(rows) == len(expected) > 550
    actual_above = {str(p.relative_to(root)) for p in
                    (root / 'HlawkaSchatten/AboveExponent').rglob('*.lean')
                    if not any(s.startswith('.env') for s in p.relative_to(root).parts)}
    expected_above = {p for p in expected if p.startswith('HlawkaSchatten/AboveExponent/')}
    assert actual_above == expected_above, 'extra/missing above-exponent source'
    jobs = set(available_jobs())
    generated = {}
    for row in rows:
        p = relative(row['path'])
        assert p.suffix == '.lean'
        assert row['kind'] in {'authored', 'generated'}
        assert digest(root / p) == {k: row[k] for k in ['bytes', 'sha256']}, str(p)
        if row['kind'] == 'generated':
            assert row['job'] in jobs
            generated[str(p)] = row['job']
        else:
            assert 'job' not in row
    local_generated = {}
    for package, filename in [('retained', 'retained-catalog.json'),
                              ('uniform', 'catalog.json'), ('below-split', 'catalog.json')]:
        subcatalog = json.loads((HERE / package / filename).read_text())
        for row in subcatalog['sources']:
            key = row['path']
            assert key not in local_generated
            job = package + ':' + (row['job'] if package != 'below-split' else 'all157')
            local_generated[key] = job
            assert {k: expected[key][k] for k in ['bytes', 'sha256']} == {
                k: row[k] for k in ['bytes', 'sha256']}
    assert generated == local_generated
    assert len(generated) == 505
    tools = catalog['tools']
    assert len({r['path'] for r in tools}) == len(tools)
    actual_tools = files_under(HERE)
    actual_tools.pop('source-catalog.json')
    assert set(actual_tools) == {r['path'] for r in tools}, 'tool package file set changed'
    for row in tools:
        assert digest(HERE / relative(row['path'])) == {k: row[k] for k in ['bytes', 'sha256']}
    return digest(catalog_path), expected


def deadline(*_):
    raise TimeoutError('whole source-reproduction job deadline')


def main():
    if not __debug__:
        raise SystemExit("Checks require Python assertions. Disable -O, -OO and PYTHONOPTIMIZE.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-root', type=Path)
    parser.add_argument('--job')
    parser.add_argument('--list', action='store_true')
    parser.add_argument('--catalog-only', action='store_true')
    parser.add_argument('--report', type=Path)
    parser.add_argument('--seconds', type=int, default=540)
    args = parser.parse_args()
    if args.list:
        assert args.job is None and not args.catalog_only
        print('\n'.join(available_jobs()))
        return 0
    assert args.source_root and args.report
    assert args.catalog_only != (args.job is not None)
    assert 1 <= args.seconds <= 540
    root = safe(args.source_root).resolve()
    report_path = safe(args.report).resolve()
    assert root.is_dir() and not report_path.exists()
    assert not report_path.is_relative_to(HERE), 'reports must be outside the frozen tool package'
    assert not report_path.is_relative_to(root), 'reports must be outside the read-only source root'
    assert report_path.suffix == '.json'
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(590)
    started = time.monotonic()
    result = dict(status='ERROR', job=args.job,
                  scope='Source catalog and byte reproduction only; no Lean or mathematical verdict.')
    try:
        before, expected = verify_catalog(root)
        result['catalog'] = before
        if args.job:
            assert args.job in available_jobs()
            package, job = args.job.split(':', 1)
            script = 'retained_reproduction.py' if package == 'retained' else 'check.py'
            phase_started = time.monotonic()
            remaining = 590 - (phase_started - started)
            assert remaining > 0
            signal.setitimer(signal.ITIMER_REAL, min(args.seconds, remaining))
            spec = importlib.util.spec_from_file_location('certificate_source_job', HERE / package / script)
            assert spec and spec.loader
            module = importlib.util.module_from_spec(spec)
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                spec.loader.exec_module(module)
                if package == 'retained':
                    inner_result = module.check_job(root, job)
                elif package == 'uniform':
                    inner_result = module.run(root, job)
                else:
                    inner_result = module.run(root)
            result['reproduction_phase_wall_seconds'] = time.monotonic() - phase_started
            result['stdout'] = output.getvalue()
            assert inner_result['status'] == 'PASS'
            rows = inner_result['files']
            actual = {row['path']: {k: row[k] for k in ['bytes', 'sha256']} for row in rows}
            expected_job = {p: {k: row[k] for k in ['bytes', 'sha256']} for p, row in expected.items()
                            if row.get('job') == args.job}
            assert len(rows) == len(actual) and actual == expected_job and rows
            result['reproduction'] = inner_result
            remaining = 590 - (time.monotonic() - started)
            assert remaining > 0
            signal.setitimer(signal.ITIMER_REAL, remaining)
        assert verify_catalog(root)[0] == before, 'catalog/source package changed during the job'
        result['status'] = 'PASS'
    except BaseException as error:
        result['error'] = type(error).__name__ + ': ' + str(error)
    finally:
        signal.alarm(0)
        result.update(whole_wrapper_wall_seconds=time.monotonic() - started,
                      finished=datetime.datetime.now(datetime.timezone.utc).isoformat())
        report_path.parent.mkdir(parents=True, exist_ok=True)
        with report_path.open('x', encoding='utf8') as stream:
            json.dump(result, stream, indent=2)
            stream.write('\n')
    print(json.dumps(dict(status=result['status'], job=args.job, report=str(report_path))))
    return 0 if result['status'] == 'PASS' else 1


if __name__ == '__main__':
    raise SystemExit(main())
