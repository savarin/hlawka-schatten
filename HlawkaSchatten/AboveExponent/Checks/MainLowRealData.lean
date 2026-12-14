/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowAdmissibility
public import HlawkaSchatten.AboveExponent.Geometry.MainSupportCoefficients

/-!
# Exact real interpretation of original low parameters

The literal rational data and actual real support use exactly the same
coefficient formulas, bonus weights and original target.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Casting the original literal coefficients gives exactly the original real support coefficients. -/
theorem LowParameters.coefficient_cast (P : LowParameters) (j : Fin 4) (i : Fin 3) :
    (P.C j i : ℝ) = mainSupportCoefficient (fun k => (P.point k : ℝ))
      (fun k => (P.theta k : ℝ)) (P.u : ℝ) j i := by
  fin_cases j <;> fin_cases i <;>
    simp [LowParameters.C, mainSupportCoefficient, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]

/-- The same literal mixing vector has its closed real domain, without a numerical premise. -/
theorem LowParameters.theta_real_domains (P : LowParameters) (hP : P.Admissible) (i : Fin 3) :
    (P.theta i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact_mod_cast (hP.1 i).1
  · exact_mod_cast (hP.1 i).2

/-- All original row and extra weights have their actual nonnegative real signs. -/
theorem LowParameters.bonus_real_nonneg (P : LowParameters) (hP : P.Admissible) :
    (∀ j, (0 : ℝ) ≤ (P.e j : ℝ)) ∧ (0 : ℝ) ≤ (P.u : ℝ) := by
  constructor
  · intro j
    fin_cases j
    · change (0 : ℝ) ≤ (P.weights 4 : ℝ)
      exact_mod_cast hP.2.1 4
    · change (0 : ℝ) ≤ (P.weights 5 : ℝ)
      exact_mod_cast hP.2.1 5
    · change (0 : ℝ) ≤ (P.weights 6 : ℝ)
      exact_mod_cast hP.2.1 6
    · change (0 : ℝ) ≤ (P.weights 7 : ℝ)
      exact_mod_cast hP.2.1 7
  · change (0 : ℝ) ≤ (P.weights 8 : ℝ)
    exact_mod_cast hP.2.1 8

/-- The literal target casts to the exact original real target, including epsilon and every bonus. -/
theorem LowParameters.target_cast (P : LowParameters) (knot : ℕ) :
    ((P.expectedSignature knot).target : ℝ) =
      (2 - (knotL knot : ℝ) - (9 / 2500 : ℝ)) * (∑ j : Fin 3, (P.point j : ℝ)) +
        (knotL knot : ℝ) + (9 / 2500 : ℝ) + (∑ j : Fin 4, (P.e j : ℝ)) + (P.u : ℝ) := by
  norm_num [LowParameters.expectedSignature]
  <;> ring

end HlawkaSchatten.AboveExponent.Checks.MainLow
