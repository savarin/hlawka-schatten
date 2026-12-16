/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.NormalizedDiscriminant

/-! A cleared discriminant pays its mass denominator and the sign of its multiplier. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem normalized_discriminant_of_mass_fraction {alpha k H q m : ℝ}
    (hq : 0 < q) (hm : q / (2 + q) ≤ m)
    (hpaid : alpha ^ 2 * (2 + q) < 4 * k * (H - k) * q) :
    alpha ^ 2 ≤ 4 * k * (H - k) * m := by
  have hden : 0 < 2 + q := by linarith only [hq]
  have hprod : 0 < 4 * k * (H - k) * q :=
    (mul_nonneg (sq_nonneg alpha) hden.le).trans_lt hpaid
  have hfactor : 0 < 4 * k * (H - k) := by
    by_contra h
    exact (not_le_of_gt hprod)
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hq.le)
  have hdiv : alpha ^ 2 < (4 * k * (H - k) * q) / (2 + q) :=
    (lt_div_iff₀ hden).mpr hpaid
  have hfirst : alpha ^ 2 ≤ 4 * k * (H - k) * (q / (2 + q)) := by
    simpa only [mul_div_assoc] using hdiv.le
  exact hfirst.trans (mul_le_mul_of_nonneg_left hm hfactor.le)

end HlawkaSchatten.AboveExponent.Uniform
