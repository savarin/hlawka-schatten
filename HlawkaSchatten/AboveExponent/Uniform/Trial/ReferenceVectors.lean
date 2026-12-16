/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceMass
public import HlawkaSchatten.DiagonalConstruction.NormHessian

/-! Positive reflected reference vectors and their actual physical length scale. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten.DiagonalConstruction

noncomputable def scalarInputUnit (p r : ℝ) (i j : Fin 3) : ℝ :=
  if j = i then scalarTrialParameter r * scalarReferenceU p r else scalarReferenceU p r
noncomputable def scalarTotalUnit (p : ℝ) (_j : Fin 3) : ℝ := scalarReferenceA p
noncomputable def scalarInputPrices (u md mo : ℝ) (i j : Fin 3) : ℝ :=
  if j = i then md / u else mo / u
noncomputable def scalarInputLength (p r : ℝ) : ℝ :=
  scalarReferenceA p / ((1 + 2 * r) * scalarReferenceU p r)

theorem scalarInputUnit_positive {p r : ℝ} (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) (i j : Fin 3) :
    0 < scalarInputUnit p r i j := by
  have hpos := scalarTrial_positive (p := p) hr0 hr15
  have hu : 0 < scalarReferenceU p r := Real.rpow_pos_of_pos hpos.2.1 _
  by_cases hj : j = i
  · simpa only [scalarInputUnit, if_pos hj] using mul_pos hpos.1 hu
  · simpa only [scalarInputUnit, if_neg hj] using hu

theorem scalarInputUnit_powerSum {p r : ℝ} (hp : 1 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) (i : Fin 3) :
    powerSum p (scalarInputUnit p r i) = 1 := by
  have hpos := scalarTrial_positive (p := p) hr0 hr15
  have hu : 0 < scalarReferenceU p r := Real.rpow_pos_of_pos hpos.2.1 _
  have hd : 0 < scalarTrialParameter r * scalarReferenceU p r := mul_pos hpos.1 hu
  have hs : powerSum p (scalarInputUnit p r i) =
      (scalarTrialParameter r * scalarReferenceU p r) ^ p + 2 * scalarReferenceU p r ^ p := by
    fin_cases i <;> simp [powerSum, scalarInputUnit, Fin.sum_univ_three,
      abs_of_pos hu, abs_of_pos hd] <;> ring
  rw [hs, (scalarReference_coordinate_masses hp hr0 hr15).1,
    (scalarReference_coordinate_masses hp hr0 hr15).2.1]
  have hden : 0 < 2 + scalarTrialParameter r * scalarTrialT p r :=
    add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg hpos.1.le (Real.rpow_nonneg hpos.1.le _))
  field_simp [hden.ne']
  <;> ring

theorem scalarInputUnit_mass_lower {p r : ℝ} (hp : 1 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) (i j : Fin 3) :
    (scalarTrialParameter r * scalarReferenceU p r) ^ p ≤ scalarInputUnit p r i j ^ p := by
  by_cases hj : j = i
  · simp only [scalarInputUnit, if_pos hj, le_refl]
  · simpa only [scalarInputUnit, if_neg hj] using
      (scalarReference_coordinate_masses hp hr0 hr15).2.2.2

theorem scalarTotalUnit_powerSum {p : ℝ} (hp : 0 < p) : powerSum p (scalarTotalUnit p) = 1 := by
  have ha : 0 < scalarReferenceA p := Real.rpow_pos_of_pos (by norm_num) _
  have hmass : scalarReferenceA p ^ p = 1 / 3 := negative_root_mass hp (by norm_num)
  simp [powerSum, scalarTotalUnit, Fin.sum_univ_three, abs_of_pos ha, hmass]

theorem scalarInputPrices_positive {u md mo : ℝ} (hu : 0 < u) (hd : 0 < md) (ho : 0 < mo)
    (i j : Fin 3) : 0 < scalarInputPrices u md mo i j := by
  by_cases hj : j = i
  · simpa only [scalarInputPrices, if_pos hj] using div_pos hd hu
  · simpa only [scalarInputPrices, if_neg hj] using div_pos ho hu

theorem scalarInputLength_positive {p r : ℝ} (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    0 < scalarInputLength p r := by
  have hM := (scalarTrial_positive (p := p) hr0 hr15).2.1
  have hu : 0 < scalarReferenceU p r := Real.rpow_pos_of_pos hM _
  have ha : 0 < scalarReferenceA p := Real.rpow_pos_of_pos (by norm_num) _
  exact div_pos ha (mul_pos (by linarith only [hr0]) hu)

theorem scalarReferenceTheta_length {p r : ℝ} (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) (v : ℝ) :
    scalarReferenceTheta p r v * scalarInputLength p r = v := by
  have hM := (scalarTrial_positive (p := p) hr0 hr15).2.1
  have hu : 0 < scalarReferenceU p r := Real.rpow_pos_of_pos hM _
  have ha : 0 < scalarReferenceA p := Real.rpow_pos_of_pos (by norm_num) _
  have hh : 0 < 1 + 2 * r := by linarith only [hr0]
  dsimp only [scalarReferenceTheta, scalarInputLength]
  field_simp [hu.ne', ha.ne', hh.ne']
  <;> ring

end HlawkaSchatten.AboveExponent.Uniform
