/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PriceTransport

/-! The total coordinate price keeps the actual u/a ratio next to the powered a coefficient. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem total_curvature_scale {p mu u a k : ℝ} (ha : 0 < a) :
    u * (mu * k * a ^ (p - 2)) = (mu * a ^ (p - 1)) * k * (u / a) := by
  rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one ha.ne']
  field_simp [ha.ne']
  <;> ring

theorem total_coordinate_price {p mu u a k f I b m : ℝ}
    (hu : 0 < u) (ha : 0 < a) (hmu : 0 ≤ mu) (hb : 0 ≤ b) (hI : 0 < I) (hk : 0 ≤ k)
    (hcoeff : f / I ≤ mu * a ^ (p - 1)) (hratio : b ≤ u / a)
    (hpaid : m * I < f * k * b) : m / u ≤ mu * k * a ^ (p - 2) := by
  have h := price_of_factor_bounds (mul_nonneg hmu (Real.rpow_nonneg ha.le _)) hb hI hk
    (by norm_num : (0 : ℝ) < 1) hcoeff hratio (by simpa only [mul_one] using hpaid)
  have h' : m ≤ (mu * a ^ (p - 1)) * k * (u / a) := by simpa only [div_one] using h
  apply (div_le_iff₀ hu).mpr
  rw [mul_comm _ u, total_curvature_scale ha]
  exact h'

end HlawkaSchatten.AboveExponent.Uniform
