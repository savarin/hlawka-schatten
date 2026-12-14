/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.LocalTrialParameterFrame

/-! # A literal closed parameter frame retains the trial's admissible cyclic domain -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten.BelowExponent.Vertex RationalInterval Set

theorem parameterFrame_cyclic_domain (P : Parameters)
    (hA : (1/2 : ℚ) ≤ P.A) (hB : P.B ≤ 2) (hl : 0 < P.l)
    {p tau mu : ℝ} (h : List.Forall₂ Contains (parameterFrame P) [p,tau,mu]) :
    tau ∈ Icc (1/2 : ℝ) 2 ∧ 0 < mu := by
  cases h with
  | cons _ ht =>
    cases ht with
    | cons ht hm =>
      cases hm with
      | cons hm _ =>
        have hAR : (1/2 : ℝ) ≤ (P.A : ℝ) := by
          have hh : (((1/2 : ℚ) : ℝ)) ≤ (P.A : ℝ) := Rat.cast_le.mpr hA
          convert hh using 1 <;> norm_num
        have hBR : (P.B : ℝ) ≤ 2 := by exact_mod_cast hB
        have hlR : (0 : ℝ) < (P.l : ℝ) := by exact_mod_cast hl
        exact ⟨⟨hAR.trans ht.1,ht.2.trans hBR⟩,hlR.trans_le hm.1⟩
end HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
