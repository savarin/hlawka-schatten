module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicExponentialFactorsV2
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Exact rational budget in the original -.067 logarithmic rate. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem cyclic_rate_denominator_gain {p D : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hD : (17 / 25 : ℝ) ≤ D) :
    (31 / 100 : ℝ) ≤ D / (2 + D / p) := by
  have hp0 : 0 < p := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hi : 1 / p ≤ (4 / 17 : ℝ) := (div_le_iff₀ hp0).mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_right hi hD0
  have hDp : D / p ≤ (4 / 17 : ℝ) * D := by simpa only [one_div_mul_eq_div] using hm
  apply (le_div_iff₀ (show 0 < 2 + D / p by positivity)).mpr
  nlinarith only [hDp, hD]

theorem cyclic_exponential_p_gain {p D : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hD : (17 / 25 : ℝ) ≤ D) :
    (31 / 100 : ℝ) / p ^ 2 ≤
      (1 - (D / p) / (Real.exp (D / p) - 1)) / p := by
  have hp0 : 0 < p := by linarith
  have hD0 : 0 < D := by linarith
  have hx := exponential_factor_bounds (div_pos hD0 hp0)
  have hg := div_le_div_of_nonneg_right (cyclic_rate_denominator_gain hp hD)
    (sq_nonneg p)
  have he : (D / (2 + D / p)) / p ^ 2 = ((D / p) / (2 + D / p)) / p := by
    field_simp [hp0.ne']
  rw [he] at hg
  exact hg.trans (div_le_div_of_nonneg_right hx.2.2 hp0.le)

theorem cyclic_z_fraction_bound {z : ℝ} (hz : z ≤ (551 / 1000 : ℝ)) :
    z / (1 - z) ≤ (551 / 449 : ℝ) := by
  apply (div_le_iff₀ (show 0 < 1 - z by linarith)).mpr
  linarith only [hz]

theorem cyclic_rate_rational_budget {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    -(67 / 1000 : ℝ) ≤ -(4 / 25 : ℝ) / (p * (17 / 25 : ℝ)) +
      ((31 / 100 : ℝ) - (203 / 500 : ℝ) * (551 / 449 : ℝ)) / p ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hpoly : 0 ≤ (67 / 1000 : ℝ) * p ^ 2 - (4 / 17 : ℝ) * p +
      ((31 / 100 : ℝ) - (203 / 500 : ℝ) * (551 / 449 : ℝ)) := by
    nlinarith only [sq_nonneg (p - (17 / 4 : ℝ)), hp]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hp0)).mp
  have he : (-(4 / 25 : ℝ) / (p * (17 / 25 : ℝ)) +
      ((31 / 100 : ℝ) - (203 / 500 : ℝ) * (551 / 449 : ℝ)) / p ^ 2) * p ^ 2 =
      -(4 / 17 : ℝ) * p + ((31 / 100 : ℝ) - (203 / 500 : ℝ) * (551 / 449 : ℝ)) := by
    field_simp [hp0.ne'] <;> ring
  rw [he]
  linarith only [hpoly]

end HlawkaSchatten.AboveExponent.UpperRay
