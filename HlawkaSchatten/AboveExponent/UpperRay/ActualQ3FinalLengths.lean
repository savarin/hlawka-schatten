/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.M0LengthChords
public import HlawkaSchatten.AboveExponent.UpperRay.ActualQ3PairBounds
/-! # Original Q3 equation 10 and its original relative-length chord, with actual indices -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem cyclic_input_sum {p : ℝ} (X : SharpTriple p) (i : Fin 3) :
    inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)=
      lpNorm p (X.inputs i)+lpNorm p (X.inputs (projectionNext i))+lpNorm p (X.inputs (projectionPrev i)) := by
  fin_cases i <;> simp [inputSizeSum,projectionNext,projectionPrev] <;> ring

/-- The actual fixed-sum comparison retains the original SAME other-input sum. -/
theorem actual_upper_ray_balanced_M0_pair {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) :
    upperRayM0 (inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)-1) 2 ≤
      lpNorm p (stationarityPair X.inputs i) := by
  let S := inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)
  let t := lpNorm p (X.inputs i)
  have hS0 := actual_upper_ray_sum_gt hp X
  have hS1 := sharp_upper_ray_sum_le_three X
  have hs := cyclic_input_sum X i
  have hxb : (∑ j,lpNorm p (X.inputs j))-t ≤ 2 := by
    simp only [Fin.sum_univ_three]
    change S-t ≤ 2
    change S= t+lpNorm p (X.inputs (projectionNext i))+lpNorm p (X.inputs (projectionPrev i)) at hs
    linarith only [hs,X.input_le_one (projectionNext i),X.input_le_one (projectionPrev i)]
  have hax : S-1 ≤ (∑ j,lpNorm p (X.inputs j))-t := by
    simp only [Fin.sum_univ_three]
    change S-1 ≤ S-t
    linarith only [X.input_le_one i]
  have hsum : ((∑ j,lpNorm p (X.inputs j))-t)+(1+t)=(S-1)+2 := by
    simp only [Fin.sum_univ_three]
    change (S-t)+(1+t)=(S-1)+2
    ring
  have hmin := upperRayM0_fixed_sum_min
    (by dsimp only [S];linarith only [hS0] : (0:ℝ)<S-1)
    (by dsimp only [S];linarith only [hS1] : S-1≤(2:ℝ)) hax hxb hsum
  exact hmin.trans (actual_upper_ray_M0_pair hp X i)

/-- The first original equation 10, for EVERY actual pair and ALL closed p>=17/4. -/
theorem actual_upper_ray_pair_length_floor10 {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) :
    (57/100:ℝ)+(69/100:ℝ)*
      (inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)-(83/50:ℝ)) ≤
      lpNorm p (stationarityPair X.inputs i) :=
  (upperRayM0_sum_chord (actual_upper_ray_sum_gt hp X).le (sharp_upper_ray_sum_le_three X)).trans
    (actual_upper_ray_balanced_M0_pair hp X i)

private theorem actual_relative_M0 {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i k : Fin 3) (hki : k≠i) (hi : (1/2:ℝ)<lpNorm p (X.inputs i)) :
    upperRayM0 (lpNorm p (X.inputs k)+(21/100:ℝ)) (3/2:ℝ) ≤
      lpNorm p (stationarityPair X.inputs i) := by
  have hcases : k=projectionNext i ∨ k=projectionPrev i := by
    fin_cases i <;> fin_cases k <;> simp_all [projectionNext,projectionPrev]
  have hsum := cyclic_input_sum X i
  have hYY : lpNorm p (X.inputs k)+(21/100:ℝ) ≤
      (∑ j,lpNorm p (X.inputs j))-lpNorm p (X.inputs i) := by
    simp only [Fin.sum_univ_three]
    change lpNorm p (X.inputs k)+(21/100:ℝ) ≤
      inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)-lpNorm p (X.inputs i)
    rcases hcases with hk|hk
    · rw [hk]
      linarith only [hsum,actual_upper_ray_input_gt_021 hp X (projectionPrev i)]
    · rw [hk]
      linarith only [hsum,actual_upper_ray_input_gt_021 hp X (projectionNext i)]
  have hY0 : 0 < lpNorm p (X.inputs k)+(21/100:ℝ) := by linarith only [X.input_pos k]
  have hm1 := upperRayM0_mono_first hY0 hYY (by norm_num : (0:ℝ)<3/2)
  have hm2 := upperRayM0_mono_second (hY0.trans_le hYY) (by norm_num : (0:ℝ)<3/2)
    (show (3/2:ℝ)≤1+lpNorm p (X.inputs i) by linarith only [hi])
  exact (hm1.trans hm2).trans (actual_upper_ray_M0_pair hp X i)

/-- The second original equation 10; k is an input in the complementary pair, never a free replacement. -/
theorem actual_upper_ray_pair_relative_floor10 {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i k : Fin 3) (hki : k≠i) :
    (24/25:ℝ)*lpNorm p (X.inputs k) ≤ lpNorm p (stationarityPair X.inputs i) := by
  by_cases hi : lpNorm p (X.inputs i) ≤ (1/2:ℝ)
  · have h := actual_upper_ray_pair_lower8 hp X i
    have hz := (upperRayZeta_bounds hp).1
    linarith only [h,hz,hi,X.input_le_one k]
  · exact (upperRayM0_relative_floor (X.input_pos k) (X.input_le_one k)).trans
      (actual_relative_M0 hp X i k hki (lt_of_not_ge hi))

/-- The original (.47,.57)--(1,.96) chord, with ALL actual other-member indices retained. -/
theorem actual_upper_ray_pair_relative_chord {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i k : Fin 3) (hki : k≠i) (hk : (47/100:ℝ)≤lpNorm p (X.inputs k)) :
    (57/100:ℝ)+(39/53:ℝ)*(lpNorm p (X.inputs k)-(47/100:ℝ)) ≤
      lpNorm p (stationarityPair X.inputs i) := by
  by_cases hi : lpNorm p (X.inputs i) ≤ (1/2:ℝ)
  · have h := actual_upper_ray_pair_lower8 hp X i
    have hz := (upperRayZeta_bounds hp).1
    linarith only [h,hz,hi,X.input_le_one k]
  · exact (upperRayM0_relative_chord hk (X.input_le_one k)).trans
      (actual_relative_M0 hp X i k hki (lt_of_not_ge hi))

end HlawkaSchatten.AboveExponent.UpperRay
