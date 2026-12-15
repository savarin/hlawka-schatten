/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.ActualSumLength
/-! # Original actual pair and input floors, without any stationary column labels -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem cyclic_sum (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j,f j)=f i+f (projectionNext i)+f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three,projectionNext,projectionPrev] <;> ring

/-- A purely algebraic three-pair consequence retains the SAME norms and every complementary triangle. -/
theorem pair_floor_from_two_triangles (n P : Fin 3 → ℝ) (m : ℝ)
    (hsum : (∑ j,P j)=(∑ j,n j)+1+m)
    (hT : ∀ j,P j≤1+n j) (hN : ∀ j,P j≤(∑ k,n k)-n j) (i : Fin 3) :
    m+max (1-n i) |n (projectionNext i)-n (projectionPrev i)| ≤ P i := by
  have hn := cyclic_sum n i
  have hP := cyclic_sum P i
  have h0 : 1-n i ≤ P i-m := by
    linarith only [hsum,hn,hP,hN (projectionNext i),hN (projectionPrev i)]
  have h1 : |n (projectionNext i)-n (projectionPrev i)| ≤ P i-m := by
    apply abs_le.mpr
    constructor
    · linarith only [hsum,hn,hP,hT (projectionNext i),hN (projectionPrev i)]
    · linarith only [hsum,hn,hP,hN (projectionNext i),hT (projectionPrev i)]
  have h := max_le h0 h1
  linarith only [h]

theorem actual_upper_ray_pair_triangle {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (Y : SharpTriple p) (i : Fin 3) :
    lpNorm p (stationarityPair Y.inputs i) ≤
      min (1+lpNorm p (Y.inputs i))
        (inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)-lpNorm p (Y.inputs i)) := by
  have hp1 : 1≤p := by linarith only [hp]
  apply le_min
  · calc
      lpNorm p (stationarityPair Y.inputs i)=lpNorm p (stationarityTotal Y.inputs+-Y.inputs i) := by
        rw [stationarityPair,sub_eq_add_neg]
      _ ≤ lpNorm p (stationarityTotal Y.inputs)+lpNorm p (-Y.inputs i) := lpNorm_add hp1 _ _
      _ = 1+lpNorm p (Y.inputs i) := by rw [Y.total_one,lpNorm_neg]
  · have hv : stationarityPair Y.inputs i=Y.inputs (projectionNext i)+Y.inputs (projectionPrev i) := by
      ext k
      fin_cases i <;> simp [stationarityPair,stationarityTotal,Fin.sum_univ_three,
        projectionNext,projectionPrev] <;> ring
    have hsum := cyclic_sum (fun j => lpNorm p (Y.inputs j)) i
    have hs : (∑ j,lpNorm p (Y.inputs j))=
        inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
      simp only [Fin.sum_univ_three,inputSizeSum]
    rw [hs] at hsum
    rw [hv]
    have h := lpNorm_add hp1 (Y.inputs (projectionNext i)) (Y.inputs (projectionPrev i))
    linarith only [h,hsum]

/-- Original equation6, for the actual excess and all actual pair lengths. -/
theorem actual_upper_ray_pair_floor {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (Y : SharpTriple p) (i : Fin 3) :
    (1-sharpReciprocal p)*(inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)-1)+
      max (1-lpNorm p (Y.inputs i))
        |lpNorm p (Y.inputs (projectionNext i))-lpNorm p (Y.inputs (projectionPrev i))| ≤
      lpNorm p (stationarityPair Y.inputs i) := by
  have hsum := sharp_upper_ray_pair_sum Y
  have hn : (∑ j,lpNorm p (Y.inputs j))=
      inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
    simp only [Fin.sum_univ_three,inputSizeSum]
  apply pair_floor_from_two_triangles (fun j => lpNorm p (Y.inputs j))
    (fun j => lpNorm p (stationarityPair Y.inputs j))
    ((1-sharpReciprocal p)*(inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)-1))
  · simpa only [hn] using hsum
  · intro j
    exact (actual_upper_ray_pair_triangle hp Y j).trans (min_le_left _ _)
  · intro j
    rw [hn]
    exact (actual_upper_ray_pair_triangle hp Y j).trans (min_le_right _ _)

/-- The first original positive input floor .119 uses the strict actual .238 excess. -/
theorem actual_upper_ray_input_gt_0119 {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (Y : SharpTriple p) (i : Fin 3) : (119/1000:ℝ) < lpNorm p (Y.inputs i) := by
  have hm := actual_upper_ray_excess_gt hp Y
  have hfloor := actual_upper_ray_pair_floor hp Y i
  have hmax := le_max_left (1-lpNorm p (Y.inputs i))
    |lpNorm p (Y.inputs (projectionNext i))-lpNorm p (Y.inputs (projectionPrev i))|
  have htriangle := (actual_upper_ray_pair_triangle hp Y i).trans (min_le_left _ _)
  linarith only [hm,hfloor,hmax,htriangle]

end HlawkaSchatten.AboveExponent.UpperRay
