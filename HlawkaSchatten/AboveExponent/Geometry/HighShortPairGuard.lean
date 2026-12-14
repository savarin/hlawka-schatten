/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.TrialCurve
public import HlawkaSchatten.AboveExponent.Reduction.OriginalSmoothnessReserve

/-! # Original high-exponent short-pair guard for the DDD floor -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Original length/corner.txt: the SAME upper curve has delta>s/25 for 3<=p<=17/4. -/
theorem reciprocalUpperCurve_high_gap {p : ℝ} (hp3 : 3 ≤ p) (hp4 : p ≤ 17/4) :
    (p-1)/25 < 1-actualReciprocalUpperCurve p := by
  have hs : 0 < p-1 := by linarith only [hp3]
  have h0 : ¬ p-1 ≤ 19/10 := by linarith only [hp3]
  by_cases h1 : p-1 ≤ 11/5
  · have he : reciprocalCurveAffine (19/10) (11/5) (9457/10000) (8627/10000) p =
        10111/30000+(17347/15000)/(p-1) := by
      norm_num [reciprocalCurveAffine]; ring
    rw [actualReciprocalUpperCurve, if_neg h0, if_pos h1, he]
    have hprod : 0 ≤ (p-1-2)*(11/5-(p-1)) :=
      mul_nonneg (by linarith only [hp3]) (sub_nonneg.mpr h1)
    have hdiv : (17347/15000:ℝ)/(p-1) < 1-(p-1)/25-10111/30000 := by
      apply (div_lt_iff₀ hs).mpr
      nlinarith only [hp3, h1, hprod]
    linarith only [hdiv]
  by_cases h2 : p-1 ≤ 13/5
  · have he : reciprocalCurveAffine (11/5) (13/5) (8627/10000) (383/500) p =
        4683/20000+(138281/100000)/(p-1) := by
      norm_num [reciprocalCurveAffine]; ring
    rw [actualReciprocalUpperCurve, if_neg h0, if_neg h1, if_pos h2, he]
    have hprod : 0 ≤ (p-1-11/5)*(13/5-(p-1)) :=
      mul_nonneg (by linarith only [h1]) (sub_nonneg.mpr h2)
    have hdiv : (138281/100000:ℝ)/(p-1) < 1-(p-1)/25-4683/20000 := by
      apply (div_lt_iff₀ hs).mpr
      nlinarith only [h1, h2, hprod]
    linarith only [hdiv]
  · have he : reciprocalCurveAffine (13/5) (13/4) (383/500) (321/500) p =
        73/500+(403/250)/(p-1) := by
      norm_num [reciprocalCurveAffine]; ring
    rw [actualReciprocalUpperCurve, if_neg h0, if_neg h1, if_neg h2, he]
    have hprod : 0 ≤ (p-1-13/5)*(13/4-(p-1)) :=
      mul_nonneg (by linarith only [h2]) (by linarith only [hp4])
    have hdiv : (403/250:ℝ)/(p-1) < 1-(p-1)/25-73/500 := by
      apply (div_lt_iff₀ hs).mpr
      nlinarith only [h2, hp4, hprod]
    linarith only [hdiv]

/-- The original smoothness reserve and actual checked curve pay the high input-sum guard. -/
theorem SharpTriple.high_input_sum_reserve {p : ℝ} (hp : criticalExponent < p)
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17/4) (Y : SharpTriple p) :
    (4/25:ℝ) < inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)-1 := by
  have hs : 0 < p-1 := by linarith only [hp3]
  have hu := sharpReciprocal_le_upperCurve hp hp4
  have hg := reciprocalUpperCurve_high_gap hp3 hp4
  have hr := (Y.input_sum_smoothness_reserve hp).2.2
  have hd : (p-1)/25 < 1-sharpReciprocal p := by linarith only [hu, hg]
  have hf : (4/25:ℝ) < 4*(1-sharpReciprocal p)/(p-1) := by
    apply (lt_div_iff₀ hs).mpr
    linarith only [hd]
  exact hf.trans hr

/-- Every complementary pair is above the original .16 high guard, without any column premise. -/
theorem SharpTriple.high_complementary_input_sum_gt {p : ℝ} (hp : criticalExponent < p)
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17/4) (Y : SharpTriple p) (i : Fin 3) :
    (4/25:ℝ) < lpNorm p (Y.inputs (projectionNext i)) + lpNorm p (Y.inputs (projectionPrev i)) := by
  have hr := Y.high_input_sum_reserve hp hp3 hp4
  have hn := Y.input_le_one i
  have he : inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) =
      lpNorm p (Y.inputs i) + lpNorm p (Y.inputs (projectionNext i)) +
        lpNorm p (Y.inputs (projectionPrev i)) := by
    fin_cases i <;> simp [inputSizeSum, projectionNext, projectionPrev] <;> ring
  rw [he] at hr
  linarith only [hr, hn]

end HlawkaSchatten.AboveExponent
