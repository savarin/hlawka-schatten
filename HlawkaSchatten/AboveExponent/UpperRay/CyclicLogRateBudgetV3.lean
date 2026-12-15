module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicRateBudgetV4

/-! The numerical logarithmic-rate budget with all derivative inequalities explicit. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem cyclic_trial_logarithmic_rate_budget {p D dD z dz : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hD : (17 / 25 : ℝ) ≤ D)
    (hDD : -(4 / 25 : ℝ) / p ≤ dD) (hz : z ≤ (551 / 1000 : ℝ))
    (hdz : -(203 / 500 : ℝ) / p ^ 2 * z ≤ dz) :
    -(67 / 1000 : ℝ) ≤
      dD / (p * (Real.exp (D / p) - 1)) +
        (1 - (D / p) / (Real.exp (D / p) - 1)) / p + dz / (1 - z) := by
  have hp0 : 0 < p := by linarith
  have hD0 : 0 < D := by linarith
  have hE := exponential_factor_bounds (div_pos hD0 hp0)
  have hden0 : 0 < p * (Real.exp (D / p) - 1) := mul_pos hp0 hE.1
  have hden : D ≤ p * (Real.exp (D / p) - 1) := by
    have hh := mul_le_mul_of_nonneg_left hE.2.1 hp0.le
    have he : p * (D / p) = D := by field_simp [hp0.ne']
    rwa [he] at hh
  have hmono := div_le_div_of_nonneg_left
    (show (0 : ℝ) ≤ (4 / 25 : ℝ) / p by positivity) hD0 hden
  have hfloor := div_le_div_of_nonneg_left
    (show (0 : ℝ) ≤ (4 / 25 : ℝ) / p by positivity)
    (by norm_num : (0 : ℝ) < 17 / 25) hD
  have hfirst : -(4 / 25 : ℝ) / (p * (17 / 25 : ℝ)) ≤
      dD / (p * (Real.exp (D / p) - 1)) := by
    calc
      _ = -(((4 / 25 : ℝ) / p) / (17 / 25 : ℝ)) := by ring
      _ ≤ -(((4 / 25 : ℝ) / p) / D) := neg_le_neg hfloor
      _ ≤ -(((4 / 25 : ℝ) / p) / (p * (Real.exp (D / p) - 1))) := neg_le_neg hmono
      _ = (-(4 / 25 : ℝ) / p) / (p * (Real.exp (D / p) - 1)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hDD hden0.le
  have hsecond := cyclic_exponential_p_gain hp hD
  have hzden : 0 < 1 - z := by linarith
  have hzm := mul_le_mul_of_nonneg_left (cyclic_z_fraction_bound hz)
    (show (0 : ℝ) ≤ (203 / 500 : ℝ) / p ^ 2 by positivity)
  have hthird : -((203 / 500 : ℝ) * (551 / 449 : ℝ)) / p ^ 2 ≤ dz / (1 - z) := by
    calc
      _ = -(((203 / 500 : ℝ) / p ^ 2) * (551 / 449 : ℝ)) := by ring
      _ ≤ -(((203 / 500 : ℝ) / p ^ 2) * (z / (1 - z))) := neg_le_neg hzm
      _ = (-(203 / 500 : ℝ) / p ^ 2 * z) / (1 - z) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hdz hzden.le
  have hbudget := cyclic_rate_rational_budget hp
  have he : -(4 / 25 : ℝ) / (p * (17 / 25 : ℝ)) +
      ((31 / 100 : ℝ) - (203 / 500 : ℝ) * (551 / 449 : ℝ)) / p ^ 2 =
      -(4 / 25 : ℝ) / (p * (17 / 25 : ℝ)) + (31 / 100 : ℝ) / p ^ 2 +
        -((203 / 500 : ℝ) * (551 / 449 : ℝ)) / p ^ 2 := by ring
  rw [he] at hbudget
  linarith only [hfirst, hsecond, hthird, hbudget]

end HlawkaSchatten.AboveExponent.UpperRay
