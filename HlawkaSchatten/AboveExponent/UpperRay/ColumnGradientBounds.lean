module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnPowerDecayV2
public import HlawkaSchatten.ScalarBregman

/-! The original e <= v and H <= 1 payments, including negative and zero off-coordinates. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten

theorem column_gradient_nonneg_eq {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    powerGradient p x = x ^ (p - 1) := by
  by_cases he : x = 0
  · rw [he, powerGradient_zero, Real.zero_rpow (by linarith only [hp] : p - 1 ≠ 0)]
  · have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm he)
    rw [powerGradient_eq_signedPower]
    simp only [signedPower, sign_pos hx0, SignType.coe_one, one_mul, abs_of_pos hx0]

theorem column_off_gradient_le_total {p ell B w : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hpl : (47 / 25 : ℝ) ≤ p * ell) (hw : 0 ≤ w)
    (hB : B ≤ (153 / 200 : ℝ) * w) :
    powerGradient p B ≤ ell * w ^ (p - 1) := by
  have hs0 : 0 < p - 1 := by linarith only [hp]
  have hm : powerGradient p B ≤ powerGradient p ((153 / 200 : ℝ) * w) := by
    rw [powerGradient_eq_signedPower, powerGradient_eq_signedPower]
    exact (strictMono_signedPower hs0).monotone hB
  rw [column_gradient_nonneg_eq (by linarith only [hp])
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 153 / 200) hw),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 153 / 200) hw] at hm
  have hcost := mul_le_mul_of_nonneg_right (column_rho_power_below_lambda hp hpl).le
    (Real.rpow_nonneg hw (p - 1))
  exact hm.trans hcost

theorem column_stationary_input_power_le_one {p ell A B w u c : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hpl : (47 / 25 : ℝ) ≤ p * ell)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hc : c ≤ 1)
    (hB : B ≤ (153 / 200 : ℝ) * w)
    (hactual : A * powerGradient p u = c + powerGradient p B - ell * w ^ (p - 1)) :
    A * u ^ (p - 1) ≤ 1 := by
  have he := column_off_gradient_le_total hp hpl hw hB
  rw [column_gradient_nonneg_eq (by linarith only [hp]) hu] at hactual
  linarith only [hactual, he, hc]

end HlawkaSchatten.AboveExponent.UpperRay
