/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import Mathlib.Tactic.FinCases

/-!
# Actual-use signs of original low MAIN parameters

Literal correspondence checks pay these rational admissibility facts.
Their real uses retain exactly the original two capped D multipliers.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow

/-- All original supported coefficients are nonnegative, including the extra T input weight. -/
theorem LowParameters.coefficients_nonneg (P : LowParameters) (hP : P.Admissible)
    (j : Fin 4) (i : Fin 3) : 0 ≤ P.C j i := by
  have ht := hP.1 i
  have hp (k : Fin 3) : 0 ≤ P.point k := (hP.2.2.2.2.1 k).1
  have hw : 0 ≤ P.u := hP.2.1 8
  have hm (k : Fin 3) : 0 ≤ if i = k then P.theta i else 1 - P.theta i := by
    split_ifs
    · exact ht.1
    · exact sub_nonneg.mpr ht.2
  fin_cases j
  · change 0 ≤ P.theta i
    exact ht.1
  · change 0 ≤ P.point 0 * (if i = 0 then P.theta i else 1 - P.theta i)
    exact mul_nonneg (hp 0) (hm 0)
  · change 0 ≤ P.point 1 * (if i = 1 then P.theta i else 1 - P.theta i)
    exact mul_nonneg (hp 1) (hm 1)
  · change 0 ≤ P.point 2 * (if i = 2 then P.theta i else 1 - P.theta i) + P.u
    exact add_nonneg (mul_nonneg (hp 2) (hm 2)) hw

/-- The same literal Dprime caps pay both actual multipliers at every actual positive s. -/
theorem LowParameters.real_d_multiplier_caps (P : LowParameters) (hP : P.Admissible)
    {s : ℝ} (hs : 0 < s) :
    (P.weights 0 : ℝ) / s ∈ Set.Icc (0 : ℝ) (1 / s) ∧
      (P.weights 1 : ℝ) / s ∈ Set.Icc (0 : ℝ) (1 / s) := by
  have hn0 : (0 : ℝ) ≤ (P.weights 0 : ℝ) := by exact_mod_cast hP.2.1 0
  have hn1 : (0 : ℝ) ≤ (P.weights 1 : ℝ) := by exact_mod_cast hP.2.1 1
  have hc0 : (P.weights 0 : ℝ) ≤ 1 := by exact_mod_cast hP.2.2.1
  have hc1 : (P.weights 1 : ℝ) ≤ 1 := by exact_mod_cast hP.2.2.2.1
  exact ⟨⟨div_nonneg hn0 hs.le, (div_le_div_iff_of_pos_right hs).mpr hc0⟩,
    ⟨div_nonneg hn1 hs.le, (div_le_div_iff_of_pos_right hs).mpr hc1⟩⟩

/-- Every coefficient has exactly its required real nonnegative sign in the endpoint consumer. -/
theorem LowParameters.real_coefficients_nonneg (P : LowParameters) (hP : P.Admissible)
    (j : Fin 4) (i : Fin 3) : (0 : ℝ) ≤ (P.C j i : ℝ) := by
  exact_mod_cast P.coefficients_nonneg hP j i

end HlawkaSchatten.AboveExponent.Checks.MainLow
