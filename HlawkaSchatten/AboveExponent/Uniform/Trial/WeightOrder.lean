/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.StationaryAlgebra

/-! Uniform small-root power and strict weight order for the selected cyclic root. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

theorem stationary_fixed_power_lt_third : (3 / 20 : ℝ) ^ (7 / 10 : ℝ) < 1 / 3 := by
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20) _)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) < 10)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 20)]
  norm_num [Real.rpow_natCast]

theorem stationary_small_power {p r : ℝ}
    (hp : 27 / 10 ≤ p) (hr : 0 < r) (hr15 : r ≤ 3 / 20) :
    r ^ (p - 1) < r / 3 := by
  have hr1 : r ≤ 1 := by linarith
  have hs := Real.rpow_le_rpow_of_exponent_ge hr hr1
    (show (7 / 10 : ℝ) ≤ p - 2 by linarith)
  have ht := Real.rpow_le_rpow hr.le hr15 (by norm_num : (0 : ℝ) ≤ 7 / 10)
  have hpow := (hs.trans ht).trans_lt stationary_fixed_power_lt_third
  calc
    r ^ (p - 1) = r ^ (p - 2) * r := by
      rw [← Real.rpow_add_one hr.ne']
      congr 1
      ring
    _ < (1 / 3 : ℝ) * r := mul_lt_mul_of_pos_right hpow hr
    _ = r / 3 := by ring

/-- The concave lower moment, rather than an uncontrolled norm comparison, supplies the order. -/
theorem stationary_order_of_moments {r T R W : ℝ}
    (hr : 0 < r) (hr15 : r ≤ 3 / 20) (hT : T ≤ 1 - 2 * r)
    (hR0 : 0 ≤ R) (hRr : R < r / 3) (hW : (2 + T) / 3 ≤ W) :
    T + (2 + T) * R < W * (1 - R) := by
  have hR1 : R ≤ 1 := by linarith
  have hTW := mul_le_mul_of_nonneg_right hW (sub_nonneg.mpr hR1)
  have hTR : (2 + T) * R ≤ 3 * R :=
    mul_le_mul_of_nonneg_right (by linarith only [hT, hr]) hR0
  nlinarith only [hTW, hTR, hT, hRr]

theorem stationary_weights_of_lower_moment {p a u c T r : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc : 0 < c) (hT0 : 0 < T)
    (hr : 0 < r) (hr15 : r ≤ 3 / 20) (hT : T ≤ 1 - 2 * r)
    (hp : 27 / 10 ≤ p)
    (hW : (2 + T) / 3 ≤ a / u)
    (hPhi : stationaryScalarPhi T (r ^ (p - 1)) (a / u) (2 * a / c) = 0) :
    0 < stationaryInputCoefficient u c T (r ^ (p - 1)) ∧
      stationaryTotalCoefficient a c T (r ^ (p - 1)) ∈ Ioo (0 : ℝ) 1 ∧
      stationaryInputCoefficient u c T (r ^ (p - 1)) =
        2 - stationaryTotalCoefficient a c T (r ^ (p - 1)) := by
  have hR0 : 0 ≤ r ^ (p - 1) := Real.rpow_nonneg hr.le _
  have hRr := stationary_small_power hp hr hr15
  exact stationaryScalar_weights ha hu hc hT0 hR0 (by linarith only [hRr, hr15]) hPhi
    (stationary_order_of_moments hr hr15 hT hR0 hRr hW)

end HlawkaSchatten.AboveExponent.Uniform
