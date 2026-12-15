module

public import HlawkaSchatten.AboveExponent.UpperRay.PairFixedBudgetsV2

/-! Original Q7 global pair budgets applied to actual unit coordinates on the closed upper ray. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem pair_actual_global_curvature {p b C r v0 v1 : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hb : (116 / 125 : ℝ) ≤ b) (hb1 : b ≤ 1) (hC : 0 < C) (hC1 : C ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ (3 / 20 : ℝ))
    (hunit : C ^ p + 2 * (r * C) ^ p = 1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1)
    (hv0 : |v0| ≤ (69 / 100 : ℝ)) (hv1 : |v1| ≤ (69 / 100 : ℝ)) :
    let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
    let Z := (v0 - r * b) ^ 2 + (v1 - r * b) ^ 2
    let L := 1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1))
    L ≤ F * ((196 / 1000 : ℝ) * (98 / 100 : ℝ)) * Z ∧
      b * L ≤ F * ((625 / 1000 : ℝ) * (286 / 1000 : ℝ)) * Z := by
  let F : ℝ := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
  let Z : ℝ := (v0 - r * b) ^ 2 + (v1 - r * b) ^ 2
  have hp0 : 0 < p := by linarith only [hp]
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hZ : 0 ≤ Z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hquad := pair_actual_uniform_quadratic hp (le_refl (116 / 125 : ℝ)) hb hb1 hC hC1 hr hr1
    hunit hactual hv0 hv1 (by norm_num : (3 / 20 : ℝ) < 69 / 100)
    (by norm_num : (69 / 100 : ℝ) ≤ 693 / 1000)
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left original_global_pair_budgets.1.le hF) hZ
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left original_global_pair_budgets.2.le hF) hZ
  constructor
  · exact hquad.1.trans h1
  · exact hquad.2.trans h2

end HlawkaSchatten.AboveExponent.UpperRay
