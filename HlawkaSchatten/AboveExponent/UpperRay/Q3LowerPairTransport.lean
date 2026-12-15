/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.Q3SlabBounds
public import HlawkaSchatten.AboveExponent.UpperRay.Q3ReciprocalParameters
/-! # The original lower-pair tangent transported through the entire upper ray -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

/-- Exact algebraic transport; all scalar hypotheses are supplied by actual Q3 data below. -/
theorem q3_lower_pair_transport {p ell V t P E : ℝ}
    (hp : (17/4:ℝ) ≤ p) (hV : (83/50:ℝ) ≤ V) (ht : t ≤ 1)
    (hlo : (47/25:ℝ) ≤ p*ell)
    (hhi : p*ell ≤ (17/4:ℝ)*(639/1000:ℝ)+(29/500:ℝ)*(p-(17/4:ℝ)))
    (hscore : (17/4:ℝ)*(639/1000:ℝ)*(4/5:ℝ)*(V-1)+
      (17/4:ℝ)*(8/25:ℝ)*((7/5:ℝ)-(87/100:ℝ)*t-V+t) ≤ E)
    (hactual : E ≤ p*((4/5:ℝ)*ell*(V-1)-(8/25:ℝ)*(V-t-P))) :
    (7/5:ℝ)-(87/100:ℝ)*t+(3/20:ℝ)*
      max 0 ((17/4:ℝ)*(639/1000:ℝ)-p*ell) ≤ P := by
  let T := (7/5:ℝ)-(87/100:ℝ)*t
  let C := (17/4:ℝ)*(639/1000:ℝ)
  let B := V-t-T
  have hp0 : 0 < p*(8/25:ℝ) := by linarith only [hp]
  have hcore : (p-(17/4:ℝ))*(8/25:ℝ)*B+(C-p*ell)*(4/5:ℝ)*(V-1) ≤
      p*(8/25:ℝ)*(P-T) := by
    dsimp only [B,T,C]
    nlinarith only [hscore,hactual]
  have hVm : 0 ≤ (4/5:ℝ)*(V-1) := by linarith only [hV]
  have hdelta : 0 ≤ p-(17/4:ℝ) := sub_nonneg.mpr hp
  by_cases hc : C ≤ p*ell
  · have hm := mul_le_mul_of_nonneg_right hhi hVm
    have hbr : 0 ≤ (8/25:ℝ)*B-(29/500:ℝ)*(4/5:ℝ)*(V-1) := by
      dsimp only [B,T]
      linarith only [hV,ht]
    have hprod := mul_nonneg hdelta hbr
    have hdiff : 0 ≤ p*(8/25:ℝ)*(P-T) := by
      dsimp only [C] at hcore hc
      nlinarith only [hcore,hm,hprod]
    have hPT : T ≤ P := by nlinarith only [nonneg_of_mul_nonneg_right hdiff hp0]
    change T+(3/20:ℝ)*max 0 (C-p*ell) ≤ P
    rw [max_eq_left (sub_nonpos.mpr hc),mul_zero,add_zero]
    exact hPT
  · have hz0 : 0 ≤ C-p*ell := by linarith only [hc]
    have hz1 : C-p*ell ≤ (3343/4000:ℝ) := by
      dsimp only [C]
      linarith only [hlo]
    have hbr1 : 0 ≤ B-(3/20:ℝ)*(C-p*ell) := by
      dsimp only [B,T]
      linarith only [hV,ht,hz1]
    have hbr2 : 0 ≤ (4/5:ℝ)*(V-1)-(3/20:ℝ)*(17/4:ℝ)*(8/25:ℝ) := by
      linarith only [hV]
    have hm1 := mul_nonneg (mul_nonneg hdelta (by norm_num : (0:ℝ)≤8/25)) hbr1
    have hm2 := mul_nonneg hz0 hbr2
    have hdiff : 0 ≤ p*(8/25:ℝ)*(P-T-(3/20:ℝ)*(C-p*ell)) := by
      nlinarith only [hcore,hm1,hm2]
    have hPT : T+(3/20:ℝ)*(C-p*ell) ≤ P := by
      nlinarith only [nonneg_of_mul_nonneg_right hdiff hp0]
    change T+(3/20:ℝ)*max 0 (C-p*ell) ≤ P
    rwa [max_eq_right hz0]

end HlawkaSchatten.AboveExponent.UpperRay
