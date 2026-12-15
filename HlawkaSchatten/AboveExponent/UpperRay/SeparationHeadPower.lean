/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationHeadLog
/-! # Original Q4 uniform .665 head-gradient floor from actual unit mass -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks

noncomputable def separationHeadPower (p : ℝ) : ℝ :=
  (1 - 2 * (69 / 100 : ℝ) ^ p) ^ ((p - 1) / p)

theorem separation_head_power_exp {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    separationHeadPower p = Real.exp (separationHeadLog p) := by
  have hp0 : 0 < p := by linarith only [hp]
  rw [separationHeadPower, Real.rpow_def_of_pos (separation_head_base_pos hp)]
  congr 1
  dsimp only [separationHeadLog]
  field_simp [hp0.ne']
  <;> ring

theorem separation_head_power_anchor :
    (6651 / 10000 : ℝ) ≤ separationHeadPower (17 / 4 : ℝ) := by
  have hu : (69 / 100 : ℝ) ^ (13 / 4 : ℝ) ≤ (599 / 2000 : ℝ) := by
    have h := (RationalPower.natRat_rpow_le_iff
      (a := 69) (b := 100) (c := 599) (d := 2000) (m := 13) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  have he : (69 / 100 : ℝ) ^ (17 / 4 : ℝ) =
      (69 / 100 : ℝ) ^ (13 / 4 : ℝ) * (69 / 100 : ℝ) := by
    rw [show (17 / 4 : ℝ) = (13 / 4 : ℝ) + 1 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 69 / 100), Real.rpow_one]
  have hbase : (58669 / 100000 : ℝ) ≤ 1 - 2 * (69 / 100 : ℝ) ^ (17 / 4 : ℝ) := by
    rw [he]
    nlinarith only [hu]
  have hr : (6651 / 10000 : ℝ) ≤ (58669 / 100000 : ℝ) ^ (13 / 17 : ℝ) := by
    have h := (RationalPower.le_natRat_rpow_iff
      (a := 58669) (b := 100000) (c := 6651) (d := 10000) (m := 13) (n := 17)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! h using 1 <;> norm_num
  have hm := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 58669 / 100000)
    hbase (by norm_num : (0 : ℝ) ≤ 13 / 17)
  exact hr.trans (by simpa only [separationHeadPower, show
    (((17 / 4 : ℝ) - 1) / (17 / 4 : ℝ)) = (13 / 17 : ℝ) by norm_num] using hm)

theorem separation_head_power_uniform {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (6651 / 10000 : ℝ) ≤ separationHeadPower p := by
  have h := separation_head_log_monotone
    (by exact le_rfl : (17 / 4 : ℝ) ∈ Set.Ici (17 / 4 : ℝ)) hp hp
  have he := Real.exp_le_exp.mpr h
  rw [← separation_head_power_exp (le_refl (17 / 4 : ℝ)), ← separation_head_power_exp hp] at he
  exact separation_head_power_anchor.trans he

theorem separation_head_power_of_mass {p a : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (ha : 0 < a)
    (hmass : 1 - 2 * (69 / 100 : ℝ) ^ p ≤ a ^ p) :
    (133 / 200 : ℝ) < a ^ (p - 1) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs0 : 0 ≤ (p - 1) / p := div_nonneg (by linarith only [hp]) hp0.le
  have h := Real.rpow_le_rpow (separation_head_base_pos hp).le hmass hs0
  have he : (a ^ p) ^ ((p - 1) / p) = a ^ (p - 1) := by
    rw [← Real.rpow_mul ha.le]
    congr 1
    field_simp
  change separationHeadPower p ≤ _ at h
  rw [he] at h
  linarith only [h, separation_head_power_uniform hp]

theorem separation_actual_head_power {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) (hhead : 0 < X.pairUnit i i)
    (hoff : ∀ m, m ≠ i → |X.pairUnit i m| ≤ (69 / 100 : ℝ)) :
    (133 / 200 : ℝ) < (X.pairUnit i i) ^ (p - 1) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hN : projectionNext i ≠ i := by fin_cases i <;> decide
  have hP : projectionPrev i ≠ i := by fin_cases i <;> decide
  have hn := Real.rpow_le_rpow (abs_nonneg (X.pairUnit i (projectionNext i))) (hoff _ hN) hp0.le
  have hv := Real.rpow_le_rpow (abs_nonneg (X.pairUnit i (projectionPrev i))) (hoff _ hP) hp0.le
  have hs := separation_pair_unit_power_sum hp0 X i
  have he : (∑ m, |X.pairUnit i m| ^ p) = |X.pairUnit i i| ^ p +
      |X.pairUnit i (projectionNext i)| ^ p + |X.pairUnit i (projectionPrev i)| ^ p := by
    fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
  rw [he, abs_of_pos hhead] at hs
  exact separation_head_power_of_mass hp hhead (by nlinarith only [hs, hn, hv])

end HlawkaSchatten.AboveExponent.UpperRay
