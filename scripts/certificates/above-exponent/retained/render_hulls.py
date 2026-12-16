#!/usr/bin/env python3
"""Render the 35 integer-corner hull wrappers from exact planes and ordered vertices.

No Git history, archived Lean source, old coverage proof or corner evaluation is
an input. Headers preserve the original public caller interface byte for byte.
"""
from fractions import Fraction as F
from math import lcm

COPYRIGHT = """/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
"""

def rat(x):
    return f'({x.numerator} : ℝ)' if x.denominator == 1 else f'({x.numerator} / {x.denominator} : ℝ)'

def condition(row):
    a,b,m,c = row
    terms = [f'{rat(x)} * {v}' for x,v in zip([a,b,m], 'abm') if x]
    return f'{rat(c)} ≤ ' + ' + '.join(terms + [rat(F(0))])

def guards(g):
    rows = [(*map(F,p),F(c)) for p,c in g['planes']]
    return ''.join(f'    (h{i} : {condition(p)})\n' for i,p in enumerate(rows))

def hull_header(g, payload):
    head = 'theorem hull (a b m : ℝ)\n' + guards(g)
    if g['family'] == 'low':
        return head + f"""    : ∃ w : Fin {payload}.vertexCount → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ j : Fin 3, (∑ i, w i * (({payload}.parameters i).point j : ℝ)) =
          (![a, b, m] : Fin 3 → ℝ) j := by"""
    return head + f"""    : ∃ w : Fin {payload}.vertexCount → ℝ,(∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
      ∀ j : Fin 3,(∑ i,w i*(({payload}.parameters i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j := by"""

def z(n):
    return f'({n})' if n < 0 else str(n)

def z3(values):
    return '⟨' + ','.join(z(n) for n in values) + '⟩'

def row_source(values):
    return f'⟨{z3(values[:3])},{z(values[3])}⟩'

def corner_hull_source(g):
    family = {'low':'Low', 'floor':'Floor', 'peaks':'Peak'}[g['family']]
    cell = f"{g['cell']:03d}"
    payload = f'{family.lower()}CellPayload{cell}'
    header = hull_header(g, payload)
    rows = []
    for coeffs,bound in g['planes']:
        nums = [*map(F,coeffs),F(bound)]
        den = lcm(*(x.denominator for x in nums))
        rows.append([int(x*den) for x in nums])
    assert len(rows) >= 6
    points = [list(map(F,v['point'])) for v in g['vertices']]
    assert points and all(len(v)==3 for v in points)
    params = [f'HlawkaSchatten.AboveExponent.Checks.Main{family}Final.Cell{cell}.params{i}'
              for i in range(len(points))]
    namespace = f'HlawkaSchatten.AboveExponent.Checks.Main{family}Hulls.Cell{cell}'
    rowdata = '[\n' + ',\n'.join('  '+row_source(r) for r in rows) + ']'
    pointdata = '[\n' + ',\n'.join('  ⟨'+z3([v.numerator for v in p])+','+
                 z3([v.denominator for v in p])+'⟩' for p in points) + ']'
    rcases = '|'.join('rfl' for _ in rows)
    guards = [f'h{i}' for i in range(len(rows))]
    params_text = ',\n      '.join(params)
    params_vector = ', '.join(params)
    point_vector = ', '.join('⟨'+z3([v.numerator for v in p])+','+
                             z3([v.denominator for v in p])+'⟩' for p in points)
    return f'''/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.Main{family}Payloads
public import HlawkaSchatten.AboveExponent.Checks.CornerHull.Geometry

/-! Same indexed payload hull, certified by integer plane triples. -/
@[expose] public section
namespace {namespace}
open HlawkaSchatten.AboveExponent.Checks.Main{family}
open HlawkaSchatten.AboveExponent.Checks.CornerHull

def cornerRows : List Row := {rowdata}
def cornerPoints : List QPoint := {pointdata}

private theorem box_caps : CapCert cornerRows := by
  refine ⟨_,_,_,_,_,_,_,rfl,?_⟩
  unfold AxisCaps
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem corners_checked : cornerCheck cornerRows cornerPoints=true := by
  decide +kernel

private theorem indexed_points (v : Fin {len(points)}) : cornerPoints.get v=
    (![{point_vector}] : Fin {len(points)} → QPoint) v := by
  fin_cases v <;> rfl

private theorem payload_points (v : Fin {len(points)}) (j : Fin 3) :
    (cornerPoints.get v).real j=(({payload}.parameters v).point j:ℝ) := by
  change (cornerPoints.get v).real j=
    (((![{params_vector}] : Fin {len(points)} → {family}Parameters) v).point j:ℝ)
  rw [indexed_points v]
  fin_cases v <;> fin_cases j <;>
    norm_num [cornerPoints,QPoint.real,{payload},
      {params_text}]

{header}
  have hx : (![a,b,m]:R3)∈poly cornerRows := by
    intro r hr
    simp only [cornerRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with {rcases} <;>
      norm_num [linear] <;> linarith [{','.join(guards)}]
  obtain ⟨w,hw,hsum,hpoint⟩ :=
    cover_of_corners cornerRows cornerPoints box_caps corners_checked (![a,b,m]:R3) hx
  refine ⟨w,hw,hsum,?_⟩
  change ∀j : Fin 3,(∑i : Fin {len(points)},w i*(({payload}.parameters i).point j:ℝ))=
    (![a,b,m]:R3) j
  intro j
  have hp : (∑i : Fin {len(points)},w i*(cornerPoints.get i).real j)=(![a,b,m]:R3) j := hpoint j
  simpa only [payload_points] using hp

end {namespace}
'''


def low_hull_source(g):
    assert g['family']=='low'
    return corner_hull_source(g)

def floor_hull_source(g):
    assert g['family']=='floor'
    return corner_hull_source(g)

def peak_hull_source(g):
    assert g['family']=='peaks'
    return corner_hull_source(g)
