module

public import HlawkaSchatten.AboveExponent.UpperRay.OffDiagonalProfileV2
public import HlawkaSchatten.AboveExponent.Checks.Powers

/-! Exact initial value and full-ray lower bound for the original off-diagonal Q7 profile. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set Checks

theorem offDiagonalLogProfile_exp {p : ℝ} (hp : 1 < p) :
    Real.exp (offDiagonalLogProfile p) =
      (1361 / 1000 : ℝ) * ((p - 1) / 2) *
        ((3 : ℝ) ^ (-2 / p) * (5 / 8 : ℝ) ^ (13 / (4 * (p - 1)))) ^ ((p - 2) / 3) := by
  have hs : 0 < (p - 1) / 2 := by linarith
  unfold offDiagonalLogProfile
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1361 / 1000),
    Real.exp_log hs]
  congr 1
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) <
    (3 : ℝ) ^ (-2 / p) * (5 / 8 : ℝ) ^ (13 / (4 * (p - 1))))]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by norm_num : (0 : ℝ) < 3),
    Real.log_rpow (by norm_num : (0 : ℝ) < 5 / 8)]
  congr 1
  ring

theorem offDiagonalProfile_initial :
    (21 / 20 : ℝ) < Real.exp (offDiagonalLogProfile (17 / 4 : ℝ)) := by
  have h3 := (RationalPower.le_natRat_rpow_iff
    (a := 1) (b := 3) (c := 149) (d := 250) (m := 8) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h3
  have hbase : (93 / 250 : ℝ) ≤ (3 : ℝ) ^ (-(8 / 17 : ℝ)) * (5 / 8 : ℝ) := by
    have he : (3 : ℝ) ^ (-(8 / 17 : ℝ)) = (1 / 3 : ℝ) ^ (8 / 17 : ℝ) := by
      simp only [Real.rpow_neg_eq_inv_rpow, show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num]
    rw [he]
    nlinarith only [h3]
  have hr := (RationalPower.le_natRat_rpow_iff
    (a := 93) (b := 250) (c := 119) (d := 250) (m := 3) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  have hm := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 93 / 250) hbase
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [offDiagonalLogProfile_exp (by norm_num : (1 : ℝ) < 17 / 4)]
  norm_num
  nlinarith only [hr, hm]

theorem offDiagonalProfile_uniform {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (21 / 20 : ℝ) < (1361 / 1000 : ℝ) * ((p - 1) / 2) *
      ((3 : ℝ) ^ (-2 / p) * (5 / 8 : ℝ) ^ (13 / (4 * (p - 1)))) ^ ((p - 2) / 3) := by
  rw [← offDiagonalLogProfile_exp (by linarith : 1 < p)]
  exact offDiagonalProfile_initial.trans_le (Real.exp_le_exp.mpr
    (offDiagonalLogProfile_monotone (le_refl (17 / 4 : ℝ)) hp hp))

end HlawkaSchatten.AboveExponent.UpperRay
