#!/usr/bin/env python3
"""Parameterized same-weight hull adapters over original planes/vertex counts.
LOW/floor constructors recover their uniform authored pattern; no saved Lean
output is an input. Peak uses its retained original constructor template.
"""
from fractions import Fraction as F
from render_geometry import condition

COPYRIGHT = '''/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
'''

def guards(g):
    planes=[(*map(F,p),F(c)) for p,c in g['planes']]
    return ''.join(f'    (h{i} : {condition(p)})\n' for i,p in enumerate(planes))

def _uniform_low_hull_source(g):
    c=g['cell'];n=len(g['vertices']);assert g['family']=='low'
    prefix=f'HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell{c:03d}'
    old=f'HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell{c}'
    module=f'HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell{c:03d}'
    suffix='V4' if c==0 else ('FinalSplitV1' if c==9 else 'Final')
    payload=f'lowCellPayload{c:03d}'
    params='!['+', '.join(f'{prefix}.params{v}' for v in range(n))+']'
    def point(i):return f'((({params} : Fin {n} → LowParameters) {i}).point j : ℝ)'
    listed=',\n'.join('      '+prefix+'.params'+str(v) for v in range(n))
    args=' '.join('h'+str(i) for i in range(len(g['planes'])))
    return COPYRIGHT+f'''
module

public import HlawkaSchatten.AboveExponent.Checks.MainLowPayloads
public import {old}{suffix}

/-! Exact literal-point map and original guarded hull for LOW cell {c}. -/
@[expose] public section
namespace {module}
open HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Every original literal point equals its SAME guarded-hull real vertex, at every coordinate. -/
theorem point_identity (v : Fin {n}) (j : Fin 3) :
    (({payload}.parameters v).point j : ℝ) = {old}.vertices v j := by
  change {point('v')} = {old}.vertices v j
  fin_cases v <;> fin_cases j <;>
    norm_num [{payload}, {old}.vertices,
{listed}]

/-- The original guarded hull gives every coordinate of the SAME typed literal payload. -/
theorem hull (a b m : ℝ)
{guards(g)}    : ∃ w : Fin {payload}.vertexCount → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ j : Fin 3, (∑ i, w i * (({payload}.parameters i).point j : ℝ)) =
          (![a, b, m] : Fin 3 → ℝ) j := by
  obtain ⟨w, hw, hsum, ha, hb, hm⟩ := {old}.coverage a b m {args}
  refine ⟨w, hw, hsum, ?_⟩
  change ∀ j : Fin 3, (∑ i : Fin {n}, w i * {point('i')}) =
    (![a, b, m] : Fin 3 → ℝ) j
  have hpoint (i : Fin {n}) (j : Fin 3) : {point('i')} =
      {old}.vertices i j := point_identity i j
  intro j
  simp_rw [hpoint]
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hm

end {module}
'''

def floor_hull_source(g):
    c=g['cell'];n=len(g['vertices']);assert g['family']=='floor'
    prefix=f'HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell{c:03d}'
    old=f'HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell{c}'
    module=f'HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell{c:03d}'
    payload=f'floorCellPayload{c:03d}'
    params='!['+', '.join(f'{prefix}.params{v}' for v in range(n))+']'
    def point(i):return f'((({params} : Fin {n} → FloorParameters) {i}).point j:ℝ)'
    listed=',\n'.join('      '+prefix+'.params'+str(v) for v in range(n))
    args=' '.join('h'+str(i) for i in range(len(g['planes'])))
    return COPYRIGHT+f'''module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorPayloads
public import {old}Final
/-! Exact original floor cell{c} literal hull; original geometry arithmetic is not replayed. -/
@[expose] public section
namespace {module}
open HlawkaSchatten.AboveExponent.Checks.MainFloor

theorem point_identity (v : Fin {n}) (j : Fin 3) :
    (({payload}.parameters v).point j : ℝ)={old}.vertices v j := by
  change {point('v').replace('j:ℝ', 'j : ℝ')}={old}.vertices v j
  fin_cases v <;> fin_cases j <;>
    norm_num [{payload},{old}.vertices,
{listed}]

theorem hull (a b m : ℝ)
{guards(g)}    : ∃ w : Fin {payload}.vertexCount → ℝ,(∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
      ∀ j : Fin 3,(∑ i,w i*(({payload}.parameters i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j := by
  obtain ⟨w,hw,hsum,ha,hb,hm⟩ := {old}.coverage a b m {args}
  refine ⟨w,hw,hsum,?_⟩
  change ∀ j : Fin 3,(∑ i : Fin {n},w i*{point('i')})=(![a,b,m]:Fin 3 → ℝ) j
  have hpoint (i : Fin {n}) (j : Fin 3) : {point('i')}={old}.vertices i j := point_identity i j
  intro j
  simp_rw [hpoint]
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hm
end {module}
'''

def peak_hull_source(g):
    c=g['cell'];n=len(g['vertices']);assert g['family']=='peaks'
    counts={c:n}
    prefix=f'HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell{c:03d}'
    old=f'HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.PeaksCell{c}'
    module=f'HlawkaSchatten.AboveExponent.Checks.MainPeakHulls.Cell{c:03d}'
    params='!['+', '.join(f'{prefix}.params{v}' for v in range(n))+']'
    pf=f'(({params} : Fin {n} → PeakParameters) v)'
    sig='theorem hull (a b m : ℝ)\n'+guards(g)
    return f'''module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakPayloads
public import {old}Final
/-! Exact original peak cell{c} hull, all3coordinates/SAMEweights; geometry not replayed. -/
@[expose] public section
namespace {module}
open HlawkaSchatten.AboveExponent.Checks.MainPeak

theorem point_identity (v : Fin {counts[c]}) (j : Fin 3) :
    ((peakCellPayload{c:03d}.parameters v).point j:ℝ)={old}.vertices v j := by
  change ({pf}.point j:ℝ)={old}.vertices v j
  fin_cases v <;> fin_cases j <;>
    norm_num [{old}.vertices,{','.join(prefix+'.params'+str(v) for v in range(counts[c]))}]

{sig}    : ∃ w : Fin peakCellPayload{c:03d}.vertexCount → ℝ,(∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
      ∀ j : Fin 3,(∑ i,w i*((peakCellPayload{c:03d}.parameters i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j := by
  obtain ⟨w,hw,hs,ha,hb,hm⟩ := {old}.coverage a b m h0 h1 h2 h3 h4 h5 h6
  refine ⟨w,hw,hs,?_⟩
  change ∀ j : Fin 3,(∑ v : Fin {counts[c]},w v*({pf}.point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j
  have hp (v : Fin {counts[c]}) (j : Fin 3) : ({pf}.point j:ℝ)={old}.vertices v j := point_identity v j
  intro j
  simp_rw [hp]
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hm
end {module}
'''


def low_hull_source(g):
    text = _uniform_low_hull_source(g)
    c = g['cell']
    if c >= 11:
        kind = 'coverage' if c < 15 else 'geometry'
        text = text.replace(f'/-! Exact literal-point map and original guarded hull for LOW cell {c}. -/',
                            f'/-! Exact original literal points and guarded LOW hull{c}; no {kind} arithmetic replay. -/')
        text = text.replace('/-- Every original literal point equals its SAME guarded-hull real vertex, at every coordinate. -/\n', '')
        text = text.replace('/-- The original guarded hull gives every coordinate of the SAME typed literal payload. -/\n', '')
    if c >= 15:
        text = text.replace('-/\n\nmodule\n\n', '-/\nmodule\n', 1)
        text = text.replace('\n\n/-! Exact original literal points', '\n/-! Exact original literal points', 1)
        text = text.replace('\n\nend HlawkaSchatten.AboveExponent.Checks.MainLowHulls.', '\nend HlawkaSchatten.AboveExponent.Checks.MainLowHulls.', 1)
    return text
