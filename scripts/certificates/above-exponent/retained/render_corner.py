#!/usr/bin/env python3
"""Original six-row corner constructor; exact literal inputs are in this source."""
from fractions import Fraction as F

def rr(x):
    x = F(x)
    return f'({x.numerator} / {x.denominator} : ℝ)'

def fracpow(base, e, y, lower=False):
    name = 'le_natRat_rpow_iff' if lower else 'natRat_rpow_le_iff'
    params = f'(a := {base.numerator}) (b := {base.denominator}) (c := {y.numerator}) (d := {y.denominator}) (m := {e.numerator}) (n := {e.denominator})'
    return f'by\n    convert! ({name} {params} (by decide) (by decide) (by decide)).mpr (by decide) using 1 <;> norm_num'

def corner_source():
    rows = [('1.70', '1.72', '1.3367', '.0314', '.0258'), ('1.72', '1.74', '1.3429', '.0357', '.0246'), ('1.74', '1.78', '1.3550', '.0453', '.0222'), ('1.78', '1.83', '1.3695', '.0590', '.0196'), ('1.83', '1.90', '1.3887', '.0813', '.0164'), ('1.90', '2.00', '1.4143', '.1191', '.0128')]
    text = '/-\nCopyright (c) 2026 Ezzeri Esa. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: Ezzeri Esa\n-/\n\nmodule\n\npublic import HlawkaSchatten.AboveExponent.Checks.Powers\npublic import Mathlib.Tactic.NormNum\npublic import Mathlib.Tactic.Linarith\n\n/-!\n# The six original fixed corner comparisons\n\nThese are the literal constants of the written corner table. Every\nrational-power comparison is reduced to integer powers by the kernel.\n-/\n\n@[expose] public section\nnamespace HlawkaSchatten.AboveExponent\nopen Checks.RationalPower\n\n'
    for i, raw in enumerate(rows):
        lo, hi, c, z, r = map(F, raw)
        expo = 1 - 1 / hi
        q = (hi + 1) / (hi - 1)
        base = hi * c * F(4, 25) / F(23, 25)
        d = max(F(0), F(57, 200) * (lo - F(171, 100)))
        text += f'/-- Original fixed scalar corner cell{i}, including both closed exponent endpoints. -/\ntheorem corner_original_cell_{i} :\n    (2 : ℝ) ^ (1 - 1 / {rr(hi)}) ≤ {rr(c)} ∧\n      ({rr(hi)} * {rr(c)} * (4 / 25 : ℝ) / (23 / 25 : ℝ)) ^\n        (({rr(hi)} + 1) / ({rr(hi)} - 1)) ≤ {rr(z)} ∧\n      {rr(r)} ≤ 2 * (2 / 25 : ℝ) ^ {rr(hi)} ∧\n      {rr(z)} / (1 - 2 * {rr(z)}) < (1 + 1 / {rr(hi)}) * (2 * {rr(d)} + {rr(r)}) := by\n  have hC : (2 : ℝ) ^ {rr(expo)} ≤ {rr(c)} :=\n    {fracpow(F(2), expo, c)}\n  have hZ : {rr(base)} ^ {rr(q)} ≤ {rr(z)} :=\n    {fracpow(base, q, z)}\n  have hR : {rr(r / 2)} ≤ (2 / 25 : ℝ) ^ {rr(hi)} :=\n    {fracpow(F(2, 25), hi, r / 2, True)}\n  refine ⟨?_, ?_, ?_, ?_⟩\n  · convert! hC using 1 <;> norm_num\n  · convert! hZ using 1 <;> norm_num\n  · nlinarith only [hR]\n  · norm_num\n\n'
    text += 'end HlawkaSchatten.AboveExponent\n'
    return text
