/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.ActualQ3FinalLengths
public import HlawkaSchatten.AboveExponent.UpperRay.Q3HReciprocalParameters
public import HlawkaSchatten.AboveExponent.Geometry.ColumnClassification
/-! # Original Q4 physical two-heavy-pair reserve and both signed consequences -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Original Q4 D+E*n bound, derived from the actual equation9 and exact h/H bridge. -/
theorem separation_actual_pair_sum {p : ℝ} (hp : (17/4:ℝ) ≤ p) (X : SharpTriple p) (k : Fin 3) :
    let H := (13/4:ℝ)/(p-1)
    (7/5:ℝ)+(57/500:ℝ)*(1-H)+((447/500:ℝ)+(2/25:ℝ)*(1-H))*lpNorm p (X.inputs k) ≤
      lpNorm p (stationarityPair X.inputs (projectionNext k))+
        lpNorm p (stationarityPair X.inputs (projectionPrev k)) := by
  have h := actual_upper_ray_other_pair_lower9 hp X k
  have hH := (upper_ray_H_parameters hp).2
  have hrel := upper_ray_h_H_slack hp
  have ht := X.input_pos k
  have hgain := (actual_upper_ray_lambda_growth hp).1
  have hm := mul_le_mul_of_nonneg_right hrel
    (show (0:ℝ)≤(3/20:ℝ)+(53/500:ℝ)*lpNorm p (X.inputs k) by linarith only [ht])
  have hprod := mul_nonneg (sub_nonneg.mpr hH) ht.le
  nlinarith only [h,hH,hgain,hm,hprod]

/-- No choice of heavy axis or stationarity premise is hidden in the original numerical reserve. -/
theorem separation_heavy_length_reserve {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (k : Fin 3) :
    1 < (69/100:ℝ)*(lpNorm p (stationarityPair X.inputs (projectionNext k))+
      lpNorm p (stationarityPair X.inputs (projectionPrev k))) := by
  have h := separation_actual_pair_sum hp X k
  have hH := (upper_ray_H_parameters hp).2
  have ht := actual_upper_ray_input_gt_021 hp X k
  have hprod := mul_nonneg (sub_nonneg.mpr hH) (X.input_pos k).le
  nlinarith only [h,hH,ht,hprod]

private theorem input_coordinate_bounds {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i m : Fin 3) : -1 ≤ X.inputs i m ∧ X.inputs i m ≤ 1 := by
  have h := (norm_apply_le_lpNorm (by linarith only [hp] : (1:ℝ)≤p) (X.inputs i) m).trans
    (X.input_le_one i)
  exact abs_le.mp h

private theorem total_coordinate_bounds {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (m : Fin 3) : -1 ≤ stationarityTotal X.inputs m ∧ stationarityTotal X.inputs m ≤ 1 := by
  have h := norm_apply_le_lpNorm (by linarith only [hp] : (1:ℝ)≤p) (stationarityTotal X.inputs) m
  rw [X.total_one] at h
  exact abs_le.mp h

/-- Two opposite heavy unit pairs force the actual two input coordinates to have opposite strict signs. -/
theorem separation_opposite_heavy_inputs {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69/100:ℝ)≤X.pairUnit (projectionNext k) m)
    (hminus : X.pairUnit (projectionPrev k) m≤-(69/100:ℝ)) :
    X.inputs (projectionNext k) m < 0 ∧ 0 < X.inputs (projectionPrev k) m ∧
      1 < X.inputs (projectionPrev k) m-X.inputs (projectionNext k) m := by
  have hP := (le_div_iff₀ (X.pair_pos (projectionNext k))).mp hplus
  have hN := (div_le_iff₀ (X.pair_pos (projectionPrev k))).mp hminus
  have hres := separation_heavy_length_reserve hp X k
  have hi := input_coordinate_bounds hp X (projectionNext k) m
  have hj := input_coordinate_bounds hp X (projectionPrev k) m
  change (69/100:ℝ)*lpNorm p (stationarityPair X.inputs (projectionNext k)) ≤
    stationarityTotal X.inputs m-X.inputs (projectionNext k) m at hP
  change stationarityTotal X.inputs m-X.inputs (projectionPrev k) m ≤
    -(69/100:ℝ)*lpNorm p (stationarityPair X.inputs (projectionPrev k)) at hN
  have hd : 1 < X.inputs (projectionPrev k) m-X.inputs (projectionNext k) m := by
    linarith only [hP,hN,hres]
  exact ⟨by linarith only [hd,hj.2],by linarith only [hd,hi.1],hd⟩

/-- The same-sign case forces the actual total and remaining input coordinates to be strictly positive. -/
theorem separation_same_heavy_inputs {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69/100:ℝ)≤X.pairUnit (projectionNext k) m)
    (hother : (69/100:ℝ)≤X.pairUnit (projectionPrev k) m) :
    0 < stationarityTotal X.inputs m ∧ 0 < X.inputs k m ∧
      1 < stationarityTotal X.inputs m+X.inputs k m := by
  have hP := (le_div_iff₀ (X.pair_pos (projectionNext k))).mp hplus
  have hN := (le_div_iff₀ (X.pair_pos (projectionPrev k))).mp hother
  have hres := separation_heavy_length_reserve hp X k
  have hi := input_coordinate_bounds hp X k m
  have hw := total_coordinate_bounds hp X m
  change (69/100:ℝ)*lpNorm p (stationarityPair X.inputs (projectionNext k)) ≤
    stationarityTotal X.inputs m-X.inputs (projectionNext k) m at hP
  change (69/100:ℝ)*lpNorm p (stationarityPair X.inputs (projectionPrev k)) ≤
    stationarityTotal X.inputs m-X.inputs (projectionPrev k) m at hN
  have hs : stationarityTotal X.inputs m=X.inputs k m+
      X.inputs (projectionNext k) m+X.inputs (projectionPrev k) m := by
    fin_cases k <;> simp [stationarityTotal,Fin.sum_univ_three,projectionNext,projectionPrev] <;> ring
  have hd : 1 < stationarityTotal X.inputs m+X.inputs k m := by linarith only [hP,hN,hres,hs]
  exact ⟨by linarith only [hd,hi.2],by linarith only [hd,hw.2],hd⟩

end HlawkaSchatten.AboveExponent.UpperRay
