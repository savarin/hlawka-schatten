/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.CurveTrialSoundness
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveAll
public import HlawkaSchatten.AboveExponent.Reduction.TrialUpperBounds
public import Mathlib.Tactic.FinCases

/-!
# The actual reciprocal upper curve

All original closed parts cover the full exponent interval. The final
bound uses the literal table and the kernel-checked complete finite aggregation.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

private theorem curvePart_cover (j : Fin 4) (p : ℝ)
    (hlo : (curveKnotS j.castSucc : ℝ) + 1 ≤ p)
    (hhi : p ≤ (curveKnotS (curveNext j) : ℝ) + 1) :
    ∃ r : Fin 4, p ∈ Set.Icc ((curveLeft j r : ℚ) + 1 : ℝ)
      ((curveRight j r : ℚ) + 1 : ℝ) := by
  have hleft : curveLeft j 0 = curveKnotS j.castSucc := by
    simp [curveLeft]
  have hlink01 : curveRight j 0 = curveLeft j 1 := by
    norm_num [curveRight, curveLeft]
  have hlink12 : curveRight j 1 = curveLeft j 2 := by
    norm_num [curveRight, curveLeft]
    ring
  have hlink23 : curveRight j 2 = curveLeft j 3 := by
    norm_num [curveRight, curveLeft]
    ring
  have hright : curveRight j 3 = curveKnotS (curveNext j) := by
    norm_num [curveRight, curveLeft]
    ring
  by_cases h0 : p ≤ ((curveRight j 0 : ℚ) + 1 : ℝ)
  · refine ⟨0, ?_, h0⟩
    simpa only [hleft] using hlo
  by_cases h1 : p ≤ ((curveRight j 1 : ℚ) + 1 : ℝ)
  · refine ⟨1, ?_, h1⟩
    rw [← hlink01]
    exact (lt_of_not_ge h0).le
  by_cases h2 : p ≤ ((curveRight j 2 : ℚ) + 1 : ℝ)
  · refine ⟨2, ?_, h2⟩
    rw [← hlink12]
    exact (lt_of_not_ge h1).le
  refine ⟨3, ?_, ?_⟩
  · rw [← hlink23]
    exact (lt_of_not_ge h2).le
  · simpa only [hright] using hhi

private theorem curvePieces_cover (p : ℝ) (hlo : (65 / 24 : ℝ) < p)
    (hhi : p ≤ (17 / 4 : ℝ)) :
    ∃ j : Fin 4, (curveKnotS j.castSucc : ℝ) + 1 ≤ p ∧
      p ≤ (curveKnotS (curveNext j) : ℝ) + 1 ∧
      reciprocalCurveAffine (curveKnotS j.castSucc : ℝ)
        (curveKnotS (curveNext j) : ℝ) (curveKnotL j.castSucc : ℝ)
        (curveKnotL (curveNext j) : ℝ) p = actualReciprocalUpperCurve p := by
  by_cases h0 : p - 1 ≤ 19 / 10
  · refine ⟨0, ?_, ?_, ?_⟩
    · norm_num [curveKnotS]
      linarith only [hlo]
    · norm_num [curveKnotS, curveNext]
      linarith only [h0]
    · norm_num [actualReciprocalUpperCurve, h0, curveKnotS, curveKnotL, curveNext]
  by_cases h1 : p - 1 ≤ 11 / 5
  · refine ⟨1, ?_, ?_, ?_⟩
    · norm_num [curveKnotS]
      linarith only [h0]
    · norm_num [curveKnotS, curveNext]
      linarith only [h1]
    · norm_num [actualReciprocalUpperCurve, h0, h1, curveKnotS, curveKnotL, curveNext]
  by_cases h2 : p - 1 ≤ 13 / 5
  · refine ⟨2, ?_, ?_, ?_⟩
    · norm_num [curveKnotS]
      linarith only [h1]
    · norm_num [curveKnotS, curveNext]
      linarith only [h2]
    · norm_num [actualReciprocalUpperCurve, h0, h1, h2, curveKnotS, curveKnotL, curveNext]
  refine ⟨3, ?_, ?_, ?_⟩
  · norm_num [curveKnotS]
    linarith only [h2]
  · norm_num [curveKnotS, curveNext]
    exact hhi
  · norm_num [actualReciprocalUpperCurve, h0, h1, h2, curveKnotS, curveKnotL, curveNext]

/-- A checked table pays every original closed part and every knot join. -/
theorem sharpReciprocal_le_upperCurve_of_fences
    (table : Fin 4 → Fin 4 → CurveTrialFences)
    (h : ∀ j r, curveRowCheck j r (table j r) = true)
    {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ (17/4 : ℝ)) :
    sharpReciprocal p ≤ actualReciprocalUpperCurve p := by
  obtain ⟨j, hlo, hhi, he⟩ := curvePieces_cover p (criticalExponent_gt_65_24.trans hp) hp4
  obtain ⟨r, hr⟩ := curvePart_cover j p hlo hhi
  have hz : (curveTrial j r : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    fin_cases j <;> fin_cases r <;> norm_num [curveTrial, curveKnotZ, curveNext]
  have hc := curveRowCheck_cost_negative (h j r) hr
  rw [← he]
  exact sharpReciprocal_le_of_cyclicCost_nonpos (two_lt_criticalExponent.trans hp) hz hc.le

/-- The actual upper curve uses the literal table and all sixteen paid row checks. -/
theorem sharpReciprocal_le_upperCurve {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) : sharpReciprocal p ≤ actualReciprocalUpperCurve p := by
  exact sharpReciprocal_le_upperCurve_of_fences curveTrialTable curveTrialTable_checks hp hp4

end HlawkaSchatten.AboveExponent
