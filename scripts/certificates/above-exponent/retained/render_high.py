#!/usr/bin/env python3
"""Original six-row HigherNodes renderer; no archived Lean source input."""
from fractions import Fraction as F

ROWS = [list(map(F, r.split())) for r in ['2 2.04 .916 .878 .0051 .840 .498 .637 1', '2.04 2.1 .905 .867 .006 .826 .468 .595 1', '2.1 2.2 .8885 .849 .0078 .793 .400 .534 1', '2.2 2.4 .8627 .8113 .011 .760 .305 .428 1', '2.4 2.6 .811 .750 .019 .650 .180 .344 1', '2.6 3.25 .766 .700 .022 .650 .080 .150 .9']]

def q(v):
    v = F(v)
    return '(' + str(v.numerator) + ' / ' + str(v.denominator) + ')'

def higher_nodes_source(entries):
    lines = ['module', 'public import HlawkaSchatten.AboveExponent.Checks.Powers', '/-! Final six-row one-T chord arithmetic. -/', '@[expose] public section', 'namespace HlawkaSchatten.AboveExponent.Checks.HighFinal', 'open HlawkaSchatten.BelowExponent.Vertex', 'open RationalInterval RationalPower', 'structure Parameters where', '  U : ℚ', '  L : ℚ', '  D : ℚ', '  k : ℚ', '  v : ℚ', '  h : ℚ', 'def parameters : List Parameters := [', ',\n'.join(('  ⟨' + ', '.join((q(row[j]) for j in [1, 3, 4, 5, 6, 8])) + '⟩' for row in ROWS)) + ']', 'structure Entry where', '  row : ℕ', '  i : ℚ', '  x : ℚ', '  width : ℚ', '  Hpow : RatBounds', '  Xpow : RatBounds', '  Wpow : RatBounds', '  Rpow : RatBounds', 'def entries : List Entry := [']
    rb = lambda v: '⟨' + q(v[0]) + ', ' + q(v[1]) + '⟩'
    lines += [',\n'.join(('  ⟨' + str(e['row']) + ', ' + ', '.join((q(e[k]) for k in ['i', 'x', 'width'])) + ', ' + ', '.join((rb(e[k]) for k in ['Hpow', 'Xpow', 'Wpow', 'Rpow'])) + '⟩' for e in entries)) + ']', 'def checkEntry (entry : Entry) : Bool :=', '  match parameters[entry.row]? with', '  | none => false', '  | some P =>', '    let H := (P.k - entry.i) * (1 - entry.x)', '    let rhs := 1 - P.L + P.D + (P.L - H) * entry.x +', '      (1 - (P.L - H) * entry.x) * entry.i / (P.h * P.U) -', '      (1 - entry.i / (P.h * P.U)) * (P.k - entry.i) * entry.width ^ 2 / 4', '    let wbase := entry.Hpow.lo * (1 - entry.Xpow.hi)', '    let wexp := 1 / (P.U + 1)', '    let rexp := P.U / (P.U + 1)', '    (decide (0 ≤ entry.i ∧ entry.i ≤ P.v ∧ 0 ≤ entry.x ∧ entry.x ≤ 1 ∧', '      0 ≤ entry.width ∧ 0 ≤ rhs ∧ 0 ≤ wbase) &&', '      rootFence (RatBounds.point H) P.U.num.natAbs P.U.den entry.Hpow.lo entry.Hpow.hi) &&', '    (rootFence (RatBounds.point entry.x) P.U.num.natAbs P.U.den entry.Xpow.lo entry.Xpow.hi &&', '      rootFence (RatBounds.point wbase) wexp.num.natAbs wexp.den entry.Wpow.lo entry.Wpow.hi) &&', '    (if 1 < rhs then true else', '      rootFence (RatBounds.point rhs) rexp.num.natAbs rexp.den entry.Rpow.lo entry.Rpow.hi &&', '      decide (1 < entry.Wpow.lo + entry.Rpow.lo))', '-- These are all fixed authored comparisons, discharged by the kernel.', 'set_option maxRecDepth 32768 in', 'set_option maxHeartbeats 0 in', 'theorem all_higher_nodes : entries.all checkEntry = true := by decide +kernel', 'theorem node_count : entries.length = 114 := by decide +kernel', 'end HlawkaSchatten.AboveExponent.Checks.HighFinal']
    assert len(entries) == 114
    return '\n'.join(lines) + '\n'
