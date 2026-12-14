/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.TrialCurveValues
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The original six high one-T reciprocal upper bounds

These are exact consequences of the already paid original affine curve.
The original last-row refinement starts at s=14 / 5; no new profile is tested.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

def oneTHighLower (row : Fin 6) : ℚ :=
  [2,51 / 25,21 / 10,11 / 5,12 / 5,13 / 5][row.val]'(by exact row.isLt)

def oneTHighReciprocal (row : Fin 6) : ℚ :=
  [229 / 250,181 / 200,1777 / 2000,8627 / 10000,811 / 1000,383 / 500][row.val]'(by exact row.isLt)

private theorem first_affine (p : ℝ) :
    reciprocalCurveAffine (19 / 10) (11 / 5) (9457 / 10000) (8627 / 10000) p =
      10111 / 30000 + (17347 / 15000) * (1 / (p - 1)) := by
  norm_num [reciprocalCurveAffine]
  ring

private theorem middle_affine (p : ℝ) :
    reciprocalCurveAffine (11 / 5) (13 / 5) (8627 / 10000) (383 / 500) p =
      4683 / 20000 + (138281 / 100000) * (1 / (p - 1)) := by
  norm_num [reciprocalCurveAffine]
  ring

private theorem last_affine (p : ℝ) :
    reciprocalCurveAffine (13 / 5) (13 / 4) (383 / 500) (321 / 500) p =
      73 / 500 + (403 / 250) * (1 / (p - 1)) := by
  norm_num [reciprocalCurveAffine]
  ring

private theorem high_curve_bound {p low cap : ℝ} (hlow : 2 ≤ low) (hp : low ≤ p - 1)
    (hfirst : low ≤ 11 / 5 → 10111 / 30000 + (17347 / 15000) * (1 / low) ≤ cap)
    (hmiddle : low ≤ 13 / 5 → 4683 / 20000 + (138281 / 100000) * (1 / max low (11 / 5)) ≤ cap)
    (hlast : 73 / 500 + (403 / 250) * (1 / max low (13 / 5)) ≤ cap) :
    actualReciprocalUpperCurve p ≤ cap := by
  have h0 : ¬ p - 1 ≤ 19 / 10 := by linarith only [hlow, hp]
  have hlow0 : 0 < low := by linarith only [hlow]
  have hinv := one_div_le_one_div_of_le hlow0 hp
  by_cases h1 : p - 1 ≤ 11 / 5
  · rw [actualReciprocalUpperCurve, ite_eq_right h0, ite_eq_left h1, first_affine]
    have hbound := hfirst (hp.trans h1)
    linarith only [hbound, hinv]
  by_cases h2 : p - 1 ≤ 13 / 5
  · rw [actualReciprocalUpperCurve, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, middle_affine]
    have hmax : max low (11 / 5) ≤ p - 1 := max_le hp (lt_of_not_ge h1).le
    have hpos : 0 < max low (11 / 5) := hlow0.trans_le (le_max_left _ _)
    have hinv' := one_div_le_one_div_of_le hpos hmax
    have hbound := hmiddle (hp.trans h2)
    linarith only [hbound, hinv']
  · rw [actualReciprocalUpperCurve, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, last_affine]
    have hmax : max low (13 / 5) ≤ p - 1 := max_le hp (lt_of_not_ge h2).le
    have hpos : 0 < max low (13 / 5) := hlow0.trans_le (le_max_left _ _)
    have hinv' := one_div_le_one_div_of_le hpos hmax
    linarith only [hlast, hinv']

/-- All original six row bounds follow from the actual affine reciprocal curve. -/
theorem oneT_high_curve_bound (row : Fin 6) {p : ℝ}
    (hp : (oneTHighLower row : ℝ) ≤ p - 1) :
    actualReciprocalUpperCurve p ≤ (oneTHighReciprocal row : ℝ) := by
  apply high_curve_bound (low := (oneTHighLower row : ℝ)) ?_ hp
  all_goals fin_cases row <;> norm_num [oneTHighLower, oneTHighReciprocal]

/-- The original last-row reciprocal refinement is valid on the whole closed tail. -/
theorem oneT_high_curve_tail {p : ℝ} (hp : (14 / 5 : ℝ) ≤ p - 1) :
    actualReciprocalUpperCurve p ≤ (723 / 1000 : ℝ) := by
  apply high_curve_bound (low := 14 / 5) (by norm_num) hp <;> norm_num

end HlawkaSchatten.AboveExponent
