module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnBudgetMonotoneV2

/-! Original final-sign column budget on the entire closed mass interval, without a mass oracle. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem columnScore_antitone_of_ge {rho g ell : ℝ}
    (hrho : rho ∈ Icc (0 : ℝ) (153 / 200 : ℝ)) (hell : (639 / 1000 : ℝ) ≤ ell) :
    AntitoneOn (columnScore rho g ell) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hm := columnScore_max_antitone (g := g) hrho hx hy hxy
  have hp := Real.rpow_le_rpow hx.1 hxy (by norm_num : (0 : ℝ) ≤ 13 / 17)
  have hdiff := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ ell - (639 / 1000 : ℝ) by linarith only [hell])
  unfold columnScore at hm ⊢
  nlinarith only [hm, hdiff]

theorem original_column_final_sign_endpoint :
    (69 / 100 : ℝ) ^ (13 / 4 : ℝ) <
      columnScore (357 / 500 : ℝ) (11 / 25 : ℝ) (16 / 25 : ℝ) 1 := by
  have h0 : (69 / 100 : ℝ) ^ (13 / 4 : ℝ) ≤ (301 / 1000 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 69) (b := 100) (c := 301) (d := 1000) (m := 13) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  have h1 : (11 / 25 : ℝ) ^ (17 / 4 : ℝ) ≤ (31 / 1000 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 11) (b := 25) (c := 31) (d := 1000) (m := 17) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  have hg : 0 ≤ (11 / 25 : ℝ) ^ (17 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  unfold columnScore oldColumnMass
  simp only [sub_self, mul_zero, zero_add, Real.one_rpow]
  rw [max_eq_right (by linarith only [hg] :
    (11 / 25 : ℝ) ^ (17 / 4 : ℝ) ≤ 2 * (11 / 25 : ℝ) ^ (17 / 4 : ℝ))]
  linarith only [h0, h1]

theorem column_final_sign_mass_budget {X : ℝ} (hX : X ∈ Icc (0 : ℝ) 1) :
    (69 / 100 : ℝ) ^ (13 / 4 : ℝ) + (16 / 25 : ℝ) * X ^ (13 / 17 : ℝ) <
      1 - (91 / 100 : ℝ) * oldColumnMass (357 / 500 : ℝ) (11 / 25 : ℝ) X := by
  have hm := columnScore_antitone_of_ge (g := (11 / 25 : ℝ))
    (by norm_num : (357 / 500 : ℝ) ∈ Icc 0 (153 / 200))
    (by norm_num : (639 / 1000 : ℝ) ≤ 16 / 25) hX
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) hX.2
  have h := original_column_final_sign_endpoint.trans_le hm
  unfold columnScore at h
  linarith only [h]

theorem column_final_sign_power_cost {s A : ℝ} (hs : (13 / 4 : ℝ) ≤ s)
    (hA : 0 < A) (hroot : A ^ (1 / s) ≤ (39 / 25 : ℝ) ^ (4 / 13 : ℝ)) :
    A * (3 / 4 : ℝ) ^ s < (16 / 25 : ℝ) := by
  have hs0 : 0 < s := by linarith only [hs]
  have h0 : (39 / 25 : ℝ) ^ (4 / 13 : ℝ) ≤ (23 / 20 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 39) (b := 25) (c := 23) (d := 20) (m := 4) (n := 13)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  have h1 : (69 / 80 : ℝ) ^ (13 / 4 : ℝ) ≤ (63 / 100 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 69) (b := 80) (c := 63) (d := 100) (m := 13) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  have hbase : A ^ (1 / s) * (3 / 4 : ℝ) ≤ (69 / 80 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (hroot.trans h0)
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith only [h]
  have hp := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hA.le _) (by norm_num : (0 : ℝ) ≤ 3 / 4)) hbase hs0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (by norm_num : (0 : ℝ) ≤ 3 / 4),
    ← Real.rpow_mul hA.le, one_div_mul_cancel hs0.ne', Real.rpow_one] at hp
  have hmono := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 69 / 80) (by norm_num : (69 / 80 : ℝ) ≤ 1) hs
  linarith only [hp, hmono, h1]

end HlawkaSchatten.AboveExponent.UpperRay
