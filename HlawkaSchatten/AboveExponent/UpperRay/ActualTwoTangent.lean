/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.WeightedPowerTangent
public import HlawkaSchatten.AboveExponent.UpperRay.ActualPairFloor
/-! # The original two weighted tangents at the SAME actual sharp quartet -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem cyclic_sum (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j,f j)=f i+f (projectionNext i)+f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three,projectionNext,projectionPrev] <;> ring

/-- The registered weighted power inequality is used before discarding any individual pair. -/
theorem actual_upper_ray_weighted_popoviciu {p : ℝ} (hp : (17/4:ℝ) ≤ p) (X : SharpTriple p) :
    let S := inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)
    (∑ i,(lpNorm p (stationarityPair X.inputs i))^p/(S-lpNorm p (X.inputs i))^(p-1)) ≤
      S+S^(-(p-1)) := by
  let n (i : Fin 3) := lpNorm p (X.inputs i)
  let P (i : Fin 3) := lpNorm p (stationarityPair X.inputs i)
  let S := inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)
  have hp1 : 1 < p := by linarith only [hp]
  have hS : 0 < S := zero_lt_one.trans X.input_sum_gt_one
  have hpairs (i : Fin 3) : stationarityPair X.inputs i=X.inputs (projectionNext i)+X.inputs (projectionPrev i) := by
    ext m
    fin_cases i <;> simp [stationarityPair,stationarityTotal,Fin.sum_univ_three,
      projectionNext,projectionPrev] <;> ring
  have h0 : P 0=lpNorm p (X.inputs 1+X.inputs 2) := by simp [P,hpairs,projectionNext,projectionPrev]
  have h1 : P 1=lpNorm p (X.inputs 0+X.inputs 2) := by simp [P,hpairs,projectionNext,projectionPrev,add_comm]
  have h2 : P 2=lpNorm p (X.inputs 0+X.inputs 1) := by simp [P,hpairs,projectionNext,projectionPrev]
  have ht : lpNorm p (X.inputs 0+X.inputs 1+X.inputs 2)=1 := by
    simpa only [stationarityTotal,Fin.sum_univ_three] using X.total_one
  have hw := weighted_lp_power hp1 (X.inputs 0) (X.inputs 1) (X.inputs 2)
  rw [ht,Real.one_rpow,←h0,←h1,←h2] at hw
  have hsum : n 0+n 1+n 2=S := rfl
  change P 2^p/(n 0+n 1)^(p-1)+P 1^p/(n 0+n 2)^(p-1)+
    P 0^p/(n 1+n 2)^(p-1) ≤ (n 0+n 1+n 2)+1/(n 0+n 1+n 2)^(p-1) at hw
  rw [hsum] at hw
  change (∑ i,P i^p/(S-n i)^(p-1)) ≤ S+S^(-(p-1))
  have hd0 : S-n 0=n 1+n 2 := by rw [←hsum];ring
  have hd1 : S-n 1=n 0+n 2 := by rw [←hsum];ring
  have hd2 : S-n 2=n 0+n 1 := by rw [←hsum];ring
  rw [Fin.sum_univ_three,hd0,hd1,hd2,Real.rpow_neg hS.le,←one_div]
  linarith only [hw]

/-- Three true tangent inequalities and the full weighted power budget retain the same x/y deficit coupling. -/
theorem two_tangent_deficit_lower {p x y S ell : ℝ} (n P : Fin 3 → ℝ)
    (hp : 1 < p) (hx : 0 < x) (hy : 0 < y)
    (hW : ∀ j,0 < S-n j) (hP : ∀ j,0 ≤ P j)
    (hn : (∑ j,n j)=S) (hcost : (∑ j,P j)=(2-ell)*S+ell)
    (hweighted : (∑ j,P j^p/(S-n j)^(p-1)) ≤ S+S^(-(p-1))) (i : Fin 3) :
    upperRayTangentRemainder p x y S (n i) ≤
      p*(y*ell*(S-1)+(x-y)*(S-n i-P i)) := by
  have h0 := weighted_power_deficit_tangent hp hx (hW i) (hP i)
  have h1 := weighted_power_deficit_tangent hp hy (hW (projectionNext i)) (hP (projectionNext i))
  have h2 := weighted_power_deficit_tangent hp hy (hW (projectionPrev i)) (hP (projectionPrev i))
  have hnsum := cyclic_sum n i
  rw [hn] at hnsum
  have hpsum := cyclic_sum P i
  rw [hcost] at hpsum
  have hpow := cyclic_sum (fun j => P j^p/(S-n j)^(p-1)) i
  rw [hpow] at hweighted
  have hWsum : (S-n (projectionNext i))+(S-n (projectionPrev i))=S+n i := by linarith only [hnsum]
  have hDsum : (S-n (projectionNext i)-P (projectionNext i))+
      (S-n (projectionPrev i)-P (projectionPrev i))=ell*(S-1)-(S-n i-P i) := by
    nlinarith only [hnsum,hpsum]
  have hWL := congrArg (fun a : ℝ => a*upperRayTangentValue p y) hWsum
  have hDL := congrArg (fun a : ℝ => p*y*a) hDsum
  unfold upperRayTangentRemainder
  nlinarith only [h0,h1,h2,hweighted,hWL,hDL]

/-- Exact original E at p0 is paid at the actual quartet at every p in the whole ray. -/
theorem actual_upper_ray_two_tangent {p x y : ℝ} (hp : (17/4:ℝ) ≤ p)
    (hx : 0 < x) (hy : 0 < y) (X : SharpTriple p) (i : Fin 3) :
    let S := inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)
    upperRayTangentRemainder (17/4:ℝ) x y S (lpNorm p (X.inputs i)) ≤
      p*(y*sharpReciprocal p*(S-1)+(x-y)*(S-lpNorm p (X.inputs i)-lpNorm p (stationarityPair X.inputs i))) := by
  let n (j : Fin 3) := lpNorm p (X.inputs j)
  let P (j : Fin 3) := lpNorm p (stationarityPair X.inputs j)
  let S := inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)
  have hn : (∑ j,n j)=S := by simp only [Fin.sum_univ_three,S,n,inputSizeSum]
  have hW (j : Fin 3) : 0 < S-n j :=
    (X.pair_pos j).trans_le ((actual_upper_ray_pair_triangle hp X j).trans (min_le_right _ _))
  have hcost : (∑ j,P j)=(2-sharpReciprocal p)*S+sharpReciprocal p := by
    have h := sharp_upper_ray_pair_sum X
    change (∑ j,P j)=S+1+(1-sharpReciprocal p)*(S-1) at h
    nlinarith only [h]
  have hactual := two_tangent_deficit_lower n P (by linarith only [hp] : 1 < p) hx hy
    hW (fun j => (X.pair_pos j).le) hn hcost (actual_upper_ray_weighted_popoviciu hp X) i
  have hS : 1 ≤ S := X.input_sum_gt_one.le
  have hni : |n i| ≤ S := by rw [abs_of_pos (X.input_pos i)];linarith only [hW i]
  have htransport := upperRayTangentRemainder_lower (by norm_num : (1:ℝ)<17/4) hp hx hy hS hni
  exact htransport.trans hactual

end HlawkaSchatten.AboveExponent.UpperRay
