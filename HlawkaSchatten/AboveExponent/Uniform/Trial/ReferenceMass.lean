/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarNorms
public import HlawkaSchatten.AboveExponent.Uniform.Trial.MonotoneScalars

/-! Exact coordinate masses and a same-bracket lower bound for projected curvature. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem negative_root_mass {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    (z ^ (-1 / p)) ^ p = 1 / z := by
  rw [← Real.rpow_mul hz.le]
  have he : (-1 / p) * p = (-1 : ℝ) := by field_simp [hp.ne']
  rw [he, Real.rpow_neg_one, one_div]

theorem scalarReference_coordinate_masses {p r : ℝ} (hp : 1 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarReferenceU p r ^ p = 1 / (2 + scalarTrialParameter r * scalarTrialT p r) ∧
      (scalarTrialParameter r * scalarReferenceU p r) ^ p =
        (scalarTrialParameter r * scalarTrialT p r) / (2 + scalarTrialParameter r * scalarTrialT p r) ∧
      scalarReferenceA p ^ p = 1 / 3 ∧
      (scalarTrialParameter r * scalarReferenceU p r) ^ p ≤ scalarReferenceU p r ^ p := by
  have hp0 : 0 < p := by linarith only [hp]
  have ht := (scalarTrial_positive (p := p) hr0 hr15).1
  have hM := (scalarTrial_positive (p := p) hr0 hr15).2.1
  have he : scalarInputBase p r = 2 + scalarTrialParameter r * scalarTrialT p r :=
    congrArg (fun z : ℝ => 2 + z) (scalar_nonnegative_power_pred hp ht.le)
  have hu : scalarReferenceU p r ^ p = 1 / (2 + scalarTrialParameter r * scalarTrialT p r) := by
    simpa only [scalarReferenceU, he] using negative_root_mass hp0 hM
  have hU0 : 0 < scalarReferenceU p r := Real.rpow_pos_of_pos hM _
  have hd : (scalarTrialParameter r * scalarReferenceU p r) ^ p =
      (scalarTrialParameter r * scalarTrialT p r) / (2 + scalarTrialParameter r * scalarTrialT p r) := by
    rw [Real.mul_rpow ht.le hU0.le, hu, scalar_nonnegative_power_pred hp ht.le]
    dsimp only [scalarTrialT]
    ring
  have ha : scalarReferenceA p ^ p = 1 / 3 := negative_root_mass hp0 (by norm_num)
  have ht1 : scalarTrialParameter r ≤ 1 := by dsimp only [scalarTrialParameter]; linarith only [hr0]
  have htp : scalarTrialParameter r * scalarTrialT p r ≤ 1 := by
    simpa only [scalarTrialT, scalar_nonnegative_power_pred hp ht.le] using
      Real.rpow_le_one ht.le ht1 hp0.le
  have hden : 0 ≤ 2 + scalarTrialParameter r * scalarTrialT p r := by rw [← he]; exact hM.le
  exact ⟨hu, hd, ha, by rw [hu, hd]; exact div_le_div_of_nonneg_right htp hden⟩

theorem scalarReference_diagonal_mass_lower {p r tlo Tlo : ℝ} (hp : 1 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20)
    (htlo : 0 ≤ tlo) (ht : tlo ≤ scalarTrialParameter r)
    (hTlo : 0 ≤ Tlo) (hT : Tlo ≤ scalarTrialT p r) :
    (tlo * Tlo) / (2 + tlo * Tlo) ≤ (scalarTrialParameter r * scalarReferenceU p r) ^ p := by
  have hq0 := mul_nonneg htlo hTlo
  have hT0 : 0 ≤ scalarTrialT p r := hTlo.trans hT
  have ht0 : 0 ≤ scalarTrialParameter r := htlo.trans ht
  have hq : tlo * Tlo ≤ scalarTrialParameter r * scalarTrialT p r :=
    mul_le_mul ht hT hTlo ht0
  rw [(scalarReference_coordinate_masses hp hr0 hr15).2.1]
  apply (div_le_div_iff₀ (show 0 < 2 + tlo * Tlo by linarith only [hq0])
    (show 0 < 2 + scalarTrialParameter r * scalarTrialT p r by positivity)).mpr
  nlinarith only [hq]

end HlawkaSchatten.AboveExponent.Uniform
