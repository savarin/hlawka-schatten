/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.Q3LowerPairTransport
public import HlawkaSchatten.AboveExponent.UpperRay.Q3OtherPairTransport
/-! # Original equations 8 and 9 for the SAME actual sharp quartet on the whole upper ray -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The original .15 zeta improvement is retained at EVERY actual complementary pair. -/
theorem actual_upper_ray_pair_lower8 {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) :
    (7/5:ℝ)-(87/100:ℝ)*lpNorm p (X.inputs i)+(3/20:ℝ)*upperRayZeta p ≤
      lpNorm p (stationarityPair X.inputs i) := by
  let S := inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)
  let t := lpNorm p (X.inputs i)
  let P := lpNorm p (stationarityPair X.inputs i)
  let E := upperRayTangentRemainder (17/4:ℝ) (12/25:ℝ) (4/5:ℝ) S t
  have hs := q3LowerPairScore_nonneg
    ⟨(actual_upper_ray_sum_gt hp X).le,sharp_upper_ray_sum_le_three X⟩
    ⟨(X.input_pos i).le,X.input_le_one i⟩
  have hscore : (17/4:ℝ)*(639/1000:ℝ)*(4/5:ℝ)*(S-1)+
      (17/4:ℝ)*(8/25:ℝ)*((7/5:ℝ)-(87/100:ℝ)*t-S+t) ≤ E := by
    norm_num [q3LowerPairScore] at hs
    dsimp only [E,t,S]
    nlinarith only [hs]
  have ha := actual_upper_ray_two_tangent (x:=(12/25:ℝ)) (y:=(4/5:ℝ)) hp
    (by norm_num) (by norm_num) X i
  have hactual : E ≤ p*((4/5:ℝ)*sharpReciprocal p*(S-1)-(8/25:ℝ)*(S-t-P)) := by
    dsimp only [E,S,t,P]
    nlinarith only [ha]
  exact q3_lower_pair_transport hp (actual_upper_ray_sum_gt hp X).le (X.input_le_one i)
    (sharp_upper_ray_p_lambda_gt hp).le (actual_upper_ray_lambda_growth hp).2 hscore hactual

/-- Equation 8 forces every actual member above the original .21 floor. -/
theorem actual_upper_ray_input_gt_021 {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) : (21/100:ℝ) < lpNorm p (X.inputs i) := by
  have h := actual_upper_ray_pair_lower8 hp X i
  have hz := (upperRayZeta_bounds hp).1
  have ht := (actual_upper_ray_pair_triangle hp X i).trans (min_le_left _ _)
  linarith only [h,hz,ht]

private theorem cyclic_pair_sum (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j,f j)=f i+f (projectionNext i)+f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three,projectionNext,projectionPrev] <;> ring

/-- Equation 9 with BOTH original h and Lambda-lambda gains, at every actual complementary pair. -/
theorem actual_upper_ray_other_pair_lower9 {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) :
    let h := (17/4:ℝ)/p
    (7/5:ℝ)+(447/500:ℝ)*lpNorm p (X.inputs i)+
      (1-h)*((3/20:ℝ)+(53/500:ℝ)*lpNorm p (X.inputs i))+
      (111/100:ℝ)*(upperRayLambda p-sharpReciprocal p) ≤
      lpNorm p (stationarityPair X.inputs (projectionNext i))+
        lpNorm p (stationarityPair X.inputs (projectionPrev i)) := by
  let S := inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)
  let t := lpNorm p (X.inputs i)
  let P (j : Fin 3) := lpNorm p (stationarityPair X.inputs j)
  let Q := P (projectionNext i)+P (projectionPrev i)-t
  let h := (17/4:ℝ)/p
  let E := upperRayTangentRemainder (17/4:ℝ) (17/20:ℝ) (11/20:ℝ) S t
  have hsum := sharp_upper_ray_pair_sum X
  have hcycle := cyclic_pair_sum P i
  change (∑ j,P j)=S+1+(1-sharpReciprocal p)*(S-1) at hsum
  rw [hcycle] at hsum
  have hQ : Q=S-sharpReciprocal p*(S-1)+(S-t-P i) := by
    dsimp only [Q]
    nlinarith only [hsum]
  have hh := upperRay_h_parameters hp
  have hell := (actual_upper_ray_lambda_growth hp).1
  have hbound : h*((7/5:ℝ)-(53/500:ℝ)*t)+(1-h)*(31/20:ℝ)+
      (111/100:ℝ)*(upperRayLambda p-sharpReciprocal p) ≤ Q := by
    by_cases hS : S ≤ (211/100:ℝ)
    · have hs := q3UpperPairScore_nonneg
        ⟨(actual_upper_ray_sum_gt hp X).le,hS⟩ ⟨(X.input_pos i).le,X.input_le_one i⟩
      have hscore : (17/4:ℝ)*(639/1000:ℝ)*(17/20:ℝ)*(S-1)+
          (17/4:ℝ)*(3/10:ℝ)*((7/5:ℝ)-(53/500:ℝ)*t-S) ≤ E := by
        norm_num [q3UpperPairScore] at hs
        dsimp only [E,t,S]
        nlinarith only [hs]
      have ha := actual_upper_ray_two_tangent (x:=(17/20:ℝ)) (y:=(11/20:ℝ)) hp
        (by norm_num) (by norm_num) X i
      have hactual : E ≤ p*((17/20:ℝ)*sharpReciprocal p*(S-1)+(3/10:ℝ)*(Q-S)) := by
        have hpQ := congrArg (fun a : ℝ => p*a) hQ
        dsimp only [E,S,t,P] at hpQ ⊢
        nlinarith only [ha,hpQ]
      exact q3_other_pair_transport hp (actual_upper_ray_sum_gt hp X).le hh.2.2 hell
        (upperRayLambda_growth hp) hscore hactual
    · have htriangle := (actual_upper_ray_pair_triangle hp X i).trans (min_le_right _ _)
      have hpair : 1+(1-sharpReciprocal p)*(S-1) ≤ Q := by
        dsimp only [Q,P,t,S] at *
        linarith only [hsum,htriangle]
      have hrec := sharp_upper_ray_reciprocal hp
      have hL : 0 ≤ 1-sharpReciprocal p := by linarith only [hrec.2.1,hrec.2.2.1]
      have hg := mul_le_mul_of_nonneg_left (show (111/100:ℝ)≤S-1 by linarith only [hS]) hL
      have hlarge := upperRayLambda_large_sum hh.1.le hh.2.1 (X.input_pos i).le
      change (31/20:ℝ)-h*((3/20:ℝ)+(53/500:ℝ)*t) ≤
        1+(111/100:ℝ)*(1-upperRayLambda p) at hlarge
      nlinarith only [hpair,hg,hlarge]
  change (7/5:ℝ)+(447/500:ℝ)*t+(1-h)*((3/20:ℝ)+(53/500:ℝ)*t)+
    (111/100:ℝ)*(upperRayLambda p-sharpReciprocal p) ≤ P (projectionNext i)+P (projectionPrev i)
  dsimp only [Q] at hbound
  nlinarith only [hbound]

end HlawkaSchatten.AboveExponent.UpperRay
