/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.SourceTemplateDefinitions
public import HlawkaSchatten.AboveExponent.Comparison.PhysicalSelection

/-! # Positive normalized reference rows and their exact smallest masses -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Checks.SourceTemplate

noncomputable def positiveReferenceUnit (p tau : ℝ) (i m : Fin 3) : ℝ :=
  if m = i then (normalizedModel p tau 0).d else (normalizedModel p tau 0).u

theorem positiveReferenceUnit_data {p tau : ℝ} (hp : 0 < p) (ht0 : 0 < tau) (ht1 : tau ≤ 1)
    (i : Fin 3) :
    (∀ m, 0 < positiveReferenceUnit p tau i m) ∧
      powerSum p (positiveReferenceUnit p tau i) = 1 ∧
      (∀ m, (normalizedModel p tau 0).d ≤ positiveReferenceUnit p tau i m) ∧
      (∀ m, (normalizedModel p tau 0).d^p ≤ (positiveReferenceUnit p tau i m)^p) := by
  let u := (2+tau^p)^(-1/p)
  let d := tau*u
  have hb : 0 < 2+tau^p := by positivity
  have hu : 0 < u := Real.rpow_pos_of_pos hb _
  have hd : 0 < d := mul_pos ht0 hu
  have hdu : d ≤ u := by
    dsimp only [d]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hu.le
  have hup : u^p = 1/(2+tau^p) := by
    dsimp only [u]
    rw [← Real.rpow_mul hb.le, show (-1/p)*p = (-1 : ℝ) by field_simp [hp.ne'],
      Real.rpow_neg_one, one_div]
  have hsum : d^p+u^p+u^p = 1 := by
    rw [show d = tau*u by rfl, Real.mul_rpow ht0.le hu.le, hup]
    field_simp [hb.ne']
    <;> ring
  have hpos (m : Fin 3) : 0 < positiveReferenceUnit p tau i m := by
    change 0 < if m=i then d else u
    split_ifs <;> assumption
  have hmin (m : Fin 3) : (normalizedModel p tau 0).d ≤ positiveReferenceUnit p tau i m := by
    change d ≤ if m=i then d else u
    split_ifs
    · exact le_rfl
    · exact hdu
  refine ⟨hpos, ?_, hmin, ?_⟩
  · change (∑ m : Fin 3, |if m=i then d else u|^p) = 1
    fin_cases i <;>
      norm_num [Fin.sum_univ_three, abs_of_pos hd, abs_of_pos hu] <;>
      nlinarith only [hsum]
  · intro m
    exact Real.rpow_le_rpow hd.le (hmin m) hp.le

theorem totalReferenceUnit_data {p : ℝ} (hp : 0 < p) :
    let a := (3 : ℝ)^(-1/p)
    0 < a ∧ a^p = (1/3 : ℝ) ∧ powerSum p (fun _ : Fin 3 => a) = 1 := by
  let a := (3 : ℝ)^(-1/p)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hap : a^p = (1/3 : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (-1/p)*p = (-1 : ℝ) by field_simp [hp.ne'], Real.rpow_neg_one]
    norm_num
  refine ⟨ha, hap, ?_⟩
  change (∑ _i : Fin 3, |a|^p) = 1
  rw [Fin.sum_univ_three, abs_of_pos ha, hap]
  norm_num

end HlawkaSchatten.AboveExponent
