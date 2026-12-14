/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Reduction.TrialCurve
/-! # Public original adjacent-knot frame for the full DDD interpolation -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem main_actual_adjacent_knots (p : ℝ) (hlo : (65 / 24 : ℝ) < p)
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


/-- The original adjacent reciprocal knots have a strict positive denominator. -/
theorem main_adjacent_reciprocal_order (j : Fin 4) :
    0 < 1/(curveKnotS (curveNext j):ℝ) ∧
      1/(curveKnotS (curveNext j):ℝ) < 1/(curveKnotS j.castSucc:ℝ) := by
  fin_cases j <;> norm_num [curveKnotS,curveNext]

/-- The actual parameter and its original upper curve use SAME closed two-knot mixing weights. -/
theorem main_actual_reciprocal_knots {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4) :
    ∃ (j : Fin 4) (a b : ℝ),0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧
      1/(p-1)=a*(1/(curveKnotS (curveNext j):ℝ))+b*(1/(curveKnotS j.castSucc:ℝ)) ∧
      actualReciprocalUpperCurve p=a*(curveKnotL (curveNext j):ℝ)+b*(curveKnotL j.castSucc:ℝ) ∧
      sharpReciprocal p ≤ a*(curveKnotL (curveNext j):ℝ)+b*(curveKnotL j.castSucc:ℝ) := by
  obtain ⟨j,hlo,hhi,he⟩ := main_actual_adjacent_knots p (criticalExponent_gt_65_24.trans hp) hp4
  let t := 1/(p-1)
  let t0 := 1/(curveKnotS (curveNext j):ℝ)
  let t1 := 1/(curveKnotS j.castSucc:ℝ)
  have hord := main_adjacent_reciprocal_order j
  have hden : 0 < t1-t0 := sub_pos.mpr hord.2
  have hs : 0 < p-1 := by linarith only [two_lt_criticalExponent,hp]
  have hs0 : 0 < (curveKnotS j.castSucc:ℝ) := by fin_cases j <;> norm_num [curveKnotS]
  have ht0 : t0 ≤ t := one_div_le_one_div_of_le hs (by linarith only [hhi])
  have ht1 : t ≤ t1 := one_div_le_one_div_of_le hs0 (by linarith only [hlo])
  let a := (t1-t)/(t1-t0)
  let b := (t-t0)/(t1-t0)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht1) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht0) hden.le
  have hab : a+b=1 := by dsimp only [a,b];field_simp [hden.ne'];ring
  have ht : t=a*t0+b*t1 := by dsimp only [a,b];field_simp [hden.ne'];ring
  have hc : actualReciprocalUpperCurve p=a*(curveKnotL (curveNext j):ℝ)+b*(curveKnotL j.castSucc:ℝ) := by
    rw [← he]
    change (curveKnotL j.castSucc:ℝ)+((curveKnotL (curveNext j):ℝ)-(curveKnotL j.castSucc:ℝ))*
      (t-t1)/(t0-t1)=_
    have hn : t0-t1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hord.2)
    dsimp only [a,b]
    field_simp [hden.ne',hn]
    ring
  refine ⟨j,a,b,ha,hb,hab,ht,hc,?_⟩
  rw [← hc]
  exact sharpReciprocal_le_upperCurve hp hp4

end HlawkaSchatten.AboveExponent
