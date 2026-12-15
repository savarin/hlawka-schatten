/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.Q3SlabBounds
public import HlawkaSchatten.AboveExponent.UpperRay.Q3ReciprocalParameters
/-! # The original other-pair tangent: exact transport with the full reciprocal gain -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem q3_other_pair_transport {p ell Lam h V t Q E : ℝ}
    (hp : (17/4:ℝ) ≤ p) (hV : (83/50:ℝ) ≤ V)
    (hph : p*h=(17/4:ℝ)) (hell : ell ≤ Lam)
    (hhi : p*Lam ≤ (17/4:ℝ)*(639/1000:ℝ)+(29/500:ℝ)*(p-(17/4:ℝ)))
    (hscore : (17/4:ℝ)*(639/1000:ℝ)*(17/20:ℝ)*(V-1)+
      (17/4:ℝ)*(3/10:ℝ)*((7/5:ℝ)-(53/500:ℝ)*t-V) ≤ E)
    (hactual : E ≤ p*((17/20:ℝ)*ell*(V-1)+(3/10:ℝ)*(Q-V))) :
    h*((7/5:ℝ)-(53/500:ℝ)*t)+(1-h)*(31/20:ℝ)+(111/100:ℝ)*(Lam-ell) ≤ Q := by
  let T := (7/5:ℝ)-(53/500:ℝ)*t
  let B := h*T+(1-h)*(31/20:ℝ)
  have hp0 : 0 < p*(3/10:ℝ) := by linarith only [hp]
  have hbr1 : 0 ≤ (3/10:ℝ)*(V-(31/20:ℝ))-(29/500:ℝ)*(17/20:ℝ)*(V-1) := by
    linarith only [hV]
  have hbr2 : 0 ≤ (17/20:ℝ)*(V-1)-(111/100:ℝ)*(3/10:ℝ) := by
    linarith only [hV]
  have hm1 := mul_nonneg (sub_nonneg.mpr hp) hbr1
  have hm2 := mul_nonneg (mul_nonneg (by linarith only [hp] : (0:ℝ)≤p)
    (sub_nonneg.mpr hell)) hbr2
  have hgain := mul_le_mul_of_nonneg_right hhi
    (by linarith only [hV] : (0:ℝ)≤(17/20:ℝ)*(V-1))
  have hphT := congrArg (fun x : ℝ => x*T) hph
  have hdiff : 0 ≤ p*(3/10:ℝ)*(Q-B-(111/100:ℝ)*(Lam-ell)) := by
    dsimp only [B,T] at *
    nlinarith only [hscore,hactual,hm1,hm2,hgain,hph,hphT]
  have h := nonneg_of_mul_nonneg_right hdiff hp0
  dsimp only [B,T] at h
  linarith only [h]

end HlawkaSchatten.AboveExponent.UpperRay
