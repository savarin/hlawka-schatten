#!/usr/bin/env python3
"""Original LOW/floor/peak binding constructors, with file I/O removed.
Exact structured MAIN row JSON is the only certificate input.
"""
from fractions import Fraction
import time
Q=Fraction

def q(x):
 f=Fraction(str(x));return f'({f.numerator} / {f.denominator})'

def vec(xs):return '!['+', '.join(map(q,xs))+']'

def low_binding_source(rows, cell):
    CELLS = {}
    assert [a['serial'] for a in rows] == list(range(1, 361))
    assert all((a['kind'] == 'low' for a in rows))
    for a in rows:
        n = a['serial']
        m = a['meta']
        assert len(m['point']) == 3 and len(m['theta']) == 3 and (len(m['weights']) == 9)
        assert m['knot'] in (0, 1)
        assert Q(m['s']) == [Q(17, 10), Q(2)][m['knot']]
        assert Q(m['L']) == [Q(20057, 20000), Q(18347, 20000)][m['knot']]
        proj = tuple(map(Q, m['projection']))
        kind = {(Q(0), Q(1, 9)): 'low', (Q(1, 9), Q(1)): 'high', (Q(0), Q(1)): 'whole'}[proj]
        c = CELLS.setdefault(m['cell'], dict(theta=m['theta'], kind=kind, vertices={}))
        assert tuple(map(Q, c['theta'])) == tuple(map(Q, m['theta'])) and c['kind'] == kind
        v = c['vertices'].setdefault(m['vertex'], dict(point=m['point'], weights=m['weights'], rows={}))
        assert tuple(map(Q, v['point'])) == tuple(map(Q, m['point']))
        assert tuple(map(Q, v['weights'])) == tuple(map(Q, m['weights']))
        assert m['knot'] not in v['rows']
        v['rows'][m['knot']] = n
    assert sorted(CELLS) == list(range(21))
    c = CELLS[cell]
    assert sorted(c['vertices']) == list(range(len(c['vertices'])))
    rows = [n for v in c['vertices'].values() for n in v['rows'].values()]
    imports = set()
    for n in rows:
        imports.add('MainRow1' if n == 1 else 'MainBatch%03d' % ((n - 2) // 50 + 1))
    lines = ['module', 'public import HlawkaSchatten.AboveExponent.Checks.MainLowContract']
    lines += ['public import HlawkaSchatten.AboveExponent.Checks.MainFinal.' + x for x in sorted(imports)]
    lines += ['/-! Original LOW coefficients and exact correspondence, not a physical interval theorem. -/', '@[expose] public section', f'namespace HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell{cell:03d}', 'open HlawkaSchatten.AboveExponent.Checks.MainLow', f"def theta : Fin 3 → ℚ := {vec(c['theta'])}"]
    roots = []
    for i, v in sorted(c['vertices'].items()):
        assert sorted(v['rows']) == [0, 1]
        lines += [f'def params{i} : LowParameters :=', f"  ⟨{cell}, {i}, .{c['kind']}, {vec(v['point'])}, theta, {vec(v['weights'])}⟩"]
        for knot, n in sorted(v['rows'].items()):
            name = f'checked{n}'
            lines += ['set_option maxRecDepth 32768 in', 'set_option maxHeartbeats 0 in', f'theorem {name} : params{i}.check {knot}', f'    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow{n}.row = true := by', '  decide +kernel']
            roots.append(f'HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell{cell:03d}.{name}')
    lines.append(f'end HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell{cell:03d}')
    return '\n'.join(lines) + '\n'

def floor_binding_source(rows, cell):
    start = time.monotonic()
    rs = [x for x in rows if x['meta']['cell'] == cell]
    vertices = sorted({x['meta']['vertex'] for x in rs})
    assert vertices == list(range(len(vertices)))
    xyz = rs[0]['meta']['xyz']
    assert all((x['meta']['xyz'] == xyz for x in rs))
    batches = sorted({(x['serial'] - 2) // 50 + 1 for x in rs})
    module = f'HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell{cell:03d}'
    lines = ['module', 'public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract']
    lines += [f'public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch{k:03d}' for k in batches]
    lines += ['/-! Every original floor coefficient at all five literal knots. No scalar arithmetic replay. -/', '@[expose] public section', f'namespace {module}', 'open HlawkaSchatten.AboveExponent.Checks.MainFloor', f'def xyz : Fin 3 → ℚ := {vec(xyz)}']
    roots = []
    for v in vertices:
        group = sorted([x for x in rs if x['meta']['vertex'] == v], key=lambda x: x['meta']['knot'])
        assert [x['meta']['knot'] for x in group] == list(range(5))
        m = group[0]['meta']
        assert all((all((x['meta'][k] == m[k] for k in ['point', 'd', 'e', 'f'])) for x in group))
        lines += [f'def params{v} : FloorParameters :=', f"  ⟨{cell},{v},{vec(m['point'])},xyz,{q(m['d'])},{q(m['e'])},{q(m['f'])}⟩"]
        for row in group:
            i = row['serial']
            k = row['meta']['knot']
            roots.append(f'{module}.checked{i}')
            lines += ['set_option maxRecDepth 32768 in', 'set_option maxHeartbeats 0 in', f'theorem checked{i} : params{v}.check {k}', f'    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow{i}.row = true := by', '  decide +kernel']
    lines += [f'end {module}']
    s = '\n'.join(lines) + '\n'
    return s

def peak_binding_source(rows, cell):
    start = time.monotonic()
    assert time.monotonic() - start < 60
    rs = [x for x in rows if x['meta']['cell'] == cell]
    vertices = sorted({x['meta']['vertex'] for x in rs})
    assert vertices == list(range(len(vertices)))
    xyz = rs[0]['meta']['xyz']
    assert all((x['meta']['xyz'] == xyz for x in rs))
    batches = sorted({(x['serial'] - 2) // 50 + 1 for x in rs})
    module = f'HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell{cell:03d}'
    lines = ['module', 'public import HlawkaSchatten.AboveExponent.Checks.MainPeakContract']
    lines += [f'public import HlawkaSchatten.AboveExponent.Checks.MainFinal.MainBatch{k:03d}' for k in batches]
    lines += ['/-! Every original peak coefficient, domain and capped/capped/plain tag at all5knots. -/', '@[expose] public section', f'namespace {module}', 'open HlawkaSchatten.AboveExponent.Checks.MainPeak', f'def xyz : Fin 3 → ℚ := {vec(xyz)}']
    roots = []
    for v in vertices:
        group = sorted([x for x in rs if x['meta']['vertex'] == v], key=lambda x: x['meta']['knot'])
        assert [x['meta']['knot'] for x in group] == list(range(5))
        m = group[0]['meta']
        assert len(m['weights']) == 7
        assert all((all((x['meta'][k] == m[k] for k in ['point', 'weights'])) for x in group))
        lines += [f'def params{v} : PeakParameters :=', f"  ⟨{cell},{v},{vec(m['point'])},xyz,{vec(m['weights'][:3])},{vec(m['weights'][3:])}⟩"]
        for row in group:
            i = row['serial']
            k = row['meta']['knot']
            roots.append(f'{module}.checked{i}')
            lines += ['set_option maxRecDepth 32768 in', 'set_option maxHeartbeats 0 in', f'theorem checked{i} : params{v}.check {k}', f'    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow{i}.row = true := by', '  decide +kernel']
    lines += [f'end {module}']
    s = '\n'.join(lines) + '\n'
    return s
