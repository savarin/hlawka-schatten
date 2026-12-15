module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnOffMass

/-! Direction-explicit exact fences for the original six authored global entry-budget endpoints. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem oldColumnMass_upper_of_fences {rho g X RU GU : ℝ}
    (hX : X ∈ Icc (0 : ℝ) 1)
    (hR : rho ^ (17 / 4 : ℝ) ≤ RU) (hG : g ^ (17 / 4 : ℝ) ≤ GU) :
    oldColumnMass rho g X ≤ max (RU * (1 - X) + GU) (2 * GU) := by
  unfold oldColumnMass
  apply max_le_max
  · have h := mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hX.2)
    linarith only [h, hG]
  · linarith only [hG]

theorem column_budget_payment_of_fences {rho g X ell c loss RU GU XU CU LU : ℝ}
    (hX : X ∈ Icc (0 : ℝ) 1) (hell0 : 0 ≤ ell) (hell2 : ell ≤ 2)
    (hR : rho ^ (17 / 4 : ℝ) ≤ RU) (hG : g ^ (17 / 4 : ℝ) ≤ GU)
    (hXP : X ^ (13 / 17 : ℝ) ≤ XU) (hCP : c ^ (13 / 4 : ℝ) ≤ CU) (hL : loss ≤ LU)
    (hcompare : ell * XU + (2 - ell) * CU + LU +
      (91 / 100 : ℝ) * max (RU * (1 - X) + GU) (2 * GU) < 1) :
    ell * X ^ (13 / 17 : ℝ) + (2 - ell) * c ^ (13 / 4 : ℝ) + loss <
      1 - (91 / 100 : ℝ) * oldColumnMass rho g X := by
  have hmass := oldColumnMass_upper_of_fences hX hR hG
  have hm := mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 91 / 100)
  have hx := mul_le_mul_of_nonneg_left hXP hell0
  have hc := mul_le_mul_of_nonneg_left hCP (show 0 ≤ 2 - ell by linarith only [hell2])
  linarith only [hm, hx, hc, hL, hcompare]

end HlawkaSchatten.AboveExponent.UpperRay
