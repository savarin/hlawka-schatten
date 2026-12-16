#!/usr/bin/env python3
"""Original seven-fence lower anchor; exact literals and integer bracketing only."""
from fractions import Fraction as R
SCALE=10**12

def tick():
    pass  # The controlled caller supplies the bounded source-job timeout.

def bracket(x, m, n):
    assert x > 0 and m > 0 and (n > 0)
    top = x.numerator ** m * SCALE ** n
    den = x.denominator ** m
    lo, hi = (0, 4 * SCALE)
    assert hi ** n * den > top
    while hi - lo > 1:
        tick()
        mid = (lo + hi) // 2
        if mid ** n * den <= top:
            lo = mid
        else:
            hi = mid
    assert lo ** n * den <= top < hi ** n * den
    return (R(lo, SCALE), R(hi, SCALE))

def real(x):
    return f'({x.numerator} : ℝ)' if x.denominator == 1 else f'({x.numerator} / {x.denominator} : ℝ)'

def fence(name, x, m, n, y, lower):
    left, right = (real(y), f'{real(x)} ^ ({m} / {n} : ℝ)') if lower else (f'{real(x)} ^ ({m} / {n} : ℝ)', real(y))
    method = 'le_natRat_rpow_iff' if lower else 'natRat_rpow_le_iff'
    return f'private theorem {name} : {left} ≤ {right} := by\n  have h := (RationalPower.{method}\n    (a := {x.numerator}) (b := {x.denominator})\n    (c := {y.numerator}) (d := {y.denominator}) (m := {m}) (n := {n})\n    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)\n  norm_num at h\n  exact h\n\n'

def lower_fixed_source():
    L, A = (R(317, 500), R(683, 500))
    bfactor_lo, _ = bracket(R(1, 3), 13, 17)
    _, lq_hi = bracket(L, 17, 13)
    aq_lo, _ = bracket(A, 17, 13)
    p_lo = aq_lo - lq_hi / 3
    assert p_lo > 0
    proot_lo, _ = bracket(p_lo, 13, 17)
    two_lo, _ = bracket(R(2), 4, 17)
    _, quarter_hi = bracket(R(1, 4), 17, 4)
    pair_base = 1 + 2 * quarter_hi
    _, pair_hi = bracket(pair_base, 4, 17)
    surplus = two_lo * proot_lo + 2 * L * bfactor_lo - 2 * pair_hi
    assert surplus > 0, ('Fixed scalar fence inconclusive', str(surplus))
    rows = [('factor_lower', R(1, 3), 13, 17, bfactor_lo, True), ('lambda_power_upper', L, 17, 13, lq_hi, False), ('a_power_lower', A, 17, 13, aq_lo, True), ('difference_root_lower', p_lo, 13, 17, proot_lo, True), ('two_root_lower', R(2), 4, 17, two_lo, True), ('quarter_power_upper', R(1, 4), 17, 4, quarter_hi, False), ('pair_root_upper', pair_base, 4, 17, pair_hi, False)]
    text = 'module\n\npublic import HlawkaSchatten.AboveExponent.Checks.Powers\npublic import Mathlib.Tactic.Linarith\npublic import Mathlib.Tactic.NormNum\npublic import Mathlib.Tactic.Positivity\n\n/-! The original fixed p=17/4 Holder constant in Appendix Q6. -/\n\n@[expose] public section\nnamespace HlawkaSchatten.AboveExponent.UpperRay\nopen Checks\n\n'
    text += ''.join((fence(*row) for row in rows))
    text += f'theorem fixed_lower_trial_constant :\n    (2 : ℝ) ^ (4 / 17 : ℝ) *\n        ({real(A)} ^ (17 / 13 : ℝ) - {real(L)} ^ (17 / 13 : ℝ) / 3) ^ (13 / 17 : ℝ) +\n      2 * {real(L)} * (1 / 3 : ℝ) ^ (13 / 17 : ℝ) >\n      2 * (1 + 2 * (1 / 4 : ℝ) ^ (17 / 4 : ℝ)) ^ (4 / 17 : ℝ) := by\n  have hP : {real(p_lo)} ≤\n      {real(A)} ^ (17 / 13 : ℝ) - {real(L)} ^ (17 / 13 : ℝ) / 3 := by\n    nlinarith only [a_power_lower, lambda_power_upper]\n  have hRoot := difference_root_lower.trans\n    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ {real(p_lo)}) hP\n      (by norm_num : (0 : ℝ) ≤ 13 / 17))\n  have hProd := mul_le_mul two_root_lower hRoot\n    (by norm_num : (0 : ℝ) ≤ {real(proot_lo)})\n    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 / 17 : ℝ))\n  have hInner : 1 + 2 * (1 / 4 : ℝ) ^ (17 / 4 : ℝ) ≤ {real(pair_base)} := by\n    nlinarith only [quarter_power_upper]\n  have hPair := (Real.rpow_le_rpow\n    (by positivity : (0 : ℝ) ≤ 1 + 2 * (1 / 4 : ℝ) ^ (17 / 4 : ℝ)) hInner\n    (by norm_num : (0 : ℝ) ≤ 4 / 17)).trans pair_root_upper\n  have hFixed : {real(two_lo)} * {real(proot_lo)} +\n      2 * {real(L)} * {real(bfactor_lo)} > 2 * {real(pair_hi)} := by norm_num\n  nlinarith only [hProd, factor_lower, hPair, hFixed]\n\nend HlawkaSchatten.AboveExponent.UpperRay\n'
    return (text, rows)
