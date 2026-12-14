/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.DirectCell

/-! # The original off-diagonal quotient equals the integral power remainder -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus

theorem powerRemainder_eq_fixed {p x y : ℝ} (hp : 2 < p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    powerRemainder p x y = (x^p-y^p-p*y^(p-1)*(x-y))/(p*(x-y)^2) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hg : y^(p-2)*y = y^(p-1) := by
    rw [← Real.rpow_add_one' hy (show p-2+1 ≠ 0 by linarith only [hp])]
    congr 1
    ring
  have hh := abs_rpow_eq_linear_add_powerRemainder hp x y
  rw [abs_of_nonneg hx, abs_of_nonneg hy, hg] at hh
  apply (eq_div_iff (mul_ne_zero hp0.ne' (pow_ne_zero 2 (sub_ne_zero.mpr hxy)))).mpr
  nlinarith only [hh]

end HlawkaSchatten.AboveExponent
