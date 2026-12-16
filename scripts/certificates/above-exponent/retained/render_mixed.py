#!/usr/bin/env python3
"""Recovered mixed-file constructors: structured numerical data plus uniform proof/checker templates.
No saved Lean text is an input. The two higher tables are explicitly recovered data.
"""
from fractions import Fraction
from render_hulls import COPYRIGHT

def q(value):
    value=Fraction(value)
    return f'({value.numerator} / {value.denominator})'

def normalized_binding_source(row):
    assert row['j']==541
    roots=row['normalized_roots'];indices=[roots[k] for k in ['a','u','r','C','d','nstar','Pstar','h','tau','lam','A']]
    count=max(indices)+1;assert count==103
    powers=sum(n['operation']=='realPower' for n in row['nodes'][:count]);assert powers==5
    guards=[]
    for guard in row['named_guards']:
        if guard['node']>=count:break
        guards.append(guard)
    assert len(guards)==13
    ids=', '.join('(.ref ⟨.interval, '+str(i)+'⟩)' for i in indices)
    return f'''module
public import HlawkaSchatten.AboveExponent.Checks.SourceEncodingEquality
public import HlawkaSchatten.AboveExponent.Checks.EndpointFinal.EndpointCell541V2CheckedList
/-! Exact concrete compiler binding for the normalized prefix of final cell541. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open ArithmeticGraph VaryingPowerTrace SourceTemplate

def sourceData : TemplateData where
  candidates := ((EndpointFinal.Cell541V2.nodes.take {count}).map Node.bounds).toArray
  powers := ((EndpointFinal.Cell541V2.nodes.take {count}).filterMap fun node =>
    match node.operation with
    | .realPower _ _ positive negative => some (positive, negative)
    | _ => none).toArray

def prefixRoots : NormalizedRoots := ⟨{ids}⟩

def prefixState : BuildState where
  nodes := (EndpointFinal.Cell541V2.nodes.take {count}).toArray
  powerNext := {powers}
  named := EndpointFinal.Cell541V2.guards.take {len(guards)}
  auxiliary := []

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compiled_normalized_prefix :
    runGraphProgram sourceData normalizedEndpointProgram emptyBuildState = some (prefixRoots, prefixState) := by
  decide +kernel

end HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
'''

def higher_charge_source(data):
    uppers=data['chargeUppers'];gaps=data['chargeGaps'];assert len(uppers)==7 and len(gaps)==6
    header=COPYRIGHT+'''
module

public import HlawkaSchatten.AboveExponent.Checks.Powers

/-!
# Original seven charge powers and six symmetric-gap endpoint comparisons

All endpoints, bounds and exponents are the original high one-T rows.
Only exact integer comparisons propose these rational fences; the kernel pays them.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower

structure ChargeUpper where
  x : ℚ
  q : ℚ
  L : ℚ

structure ChargeGap where
  x : ℚ
  q : ℚ
  D : ℚ
  high : RatBounds
  low : RatBounds

def chargeUppers : List ChargeUpper := [
'''
    header+=',\n'.join('  ⟨'+', '.join(q(x) for x in row)+'⟩' for row in uppers)+']\n\ndef chargeGaps : List ChargeGap := [\n'
    header+=',\n'.join('  ⟨'+', '.join(q(x) for x in row[:3])+', ⟨'+', '.join(q(x) for x in row[3])+'⟩, ⟨'+', '.join(q(x) for x in row[4])+'⟩⟩' for row in gaps)+']\n'
    return header+'''
def chargeUpperCheck (R : ChargeUpper) : Bool :=
  decide (0 ≤ R.x ∧ R.x ≤ 1 ∧ 1 ≤ R.q) &&
    rootFence (RatBounds.point R.x) R.q.num.natAbs R.q.den 0 R.L

def chargeGapCheck (R : ChargeGap) : Bool :=
  (decide (0 ≤ R.x ∧ R.x ≤ 1 ∧ 1 ≤ R.q ∧ 2 + R.D ≤ R.high.lo + R.low.lo) &&
    rootFence (RatBounds.point (2 - R.x)) R.q.num.natAbs R.q.den R.high.lo R.high.hi) &&
    rootFence (RatBounds.point R.x) R.q.num.natAbs R.q.den R.low.lo R.low.hi

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_charge_upper_checks : chargeUppers.all chargeUpperCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_charge_gap_checks : chargeGaps.all chargeGapCheck = true := by decide +kernel

theorem charge_endpoint_counts : chargeUppers.length = 7 ∧ chargeGaps.length = 6 := by decide +kernel

end HlawkaSchatten.AboveExponent.Checks.HighFinal
'''

def higher_side_source(data):
    ns=data['sideNValues'];families=data['sideFamilies'];assert len(ns)==6 and len(families)==10
    assert families==[[i,False] for i in range(6)]+[[i,True] for i in range(4)]
    ntext=', '.join(f'{a}/{b}' for a,b in ns)
    ftext=', '.join(f'({i},{str(flag).lower()})' for i,flag in families[:6])+',\n   '+', '.join(f'({i},{str(flag).lower()})' for i,flag in families[6:])
    return COPYRIGHT+'''
module

public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherNodeCoverage

/-!
# Original side-comparison literal coefficient data

These are the original section6 six N values, six first coefficient
families and four second families. No new point, cell or calibration.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalPower

'''+f'def sideNValues : List ℚ := [{ntext}]\n'+'''
def sideNAt (row : Fin 6) : ℚ := sideNValues[row.val]'(by exact row.isLt)

structure SideCoefficients where
  a : ℚ
  b : ℚ
  c : ℚ
  D : ℚ
  A : ℚ
  B : ℚ

def sideCoefficientsAt (row : Fin 6) (second : Bool) : SideCoefficients :=
  let P := parameterAt row
  let N := sideNAt row
  let c := P.v / 2
  if second then ⟨P.k - 3 * N / 10 - P.L / 2, P.L / 2 + 2 * N / 5, c, P.D, 3/4, 7/25⟩
  else ⟨P.k - c - P.L / 2, P.L / 2, c, P.D,
    if row.val = 5 then 13/20 else 7/10, if row.val = 5 then 33/100 else 31/100⟩

abbrev SideCoefficientDomain (S : SideCoefficients) : Prop :=
  0 < S.a ∧ 0 ≤ S.c ∧ S.c < S.b ∧ 0 < S.D ∧ 0 ≤ S.A ∧ 0 ≤ S.B ∧
    64 * S.A ^ 3 ≤ 243 * (S.D * (S.b ^ 2 - S.c ^ 2) / (2 * S.a ^ 3)) ∧
    S.B ^ 2 ≤ S.D * S.b / S.a ^ 2 ∧ 1 < S.A + S.B + S.D / (2 * S.a)

def sideFamilies : List (Fin 6 × Bool) :=
'''+f'  [{ftext}]\n'+'''
def sideFamilyCheck (rs : Fin 6 × Bool) : Bool := decide (SideCoefficientDomain (sideCoefficientsAt rs.1 rs.2))

def sideRowCheck (row : Fin 6) : Bool :=
  let P := parameterAt row
  let N := sideNAt row
  let q := P.U - 1
  decide (0 < N ∧ P.v ≤ 4 * N / 5 ∧ (4 ≤ row.val → P.v ≤ 3 * N / 5)) &&
    rootFence (RatBounds.point 3) q.num.natAbs q.den 0 (2 * P.h / N)

-- All original ten coefficient families, in their original fixed roles.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_side_family_guards : sideFamilies.all sideFamilyCheck = true := by decide +kernel

-- Six exact N power bounds and the original clipping guards.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_side_row_guards : (List.finRange 6).all sideRowCheck = true := by decide +kernel

theorem side_family_count : sideFamilies.length = 10 := by decide +kernel

end HlawkaSchatten.AboveExponent.Checks.HighFinal
'''
