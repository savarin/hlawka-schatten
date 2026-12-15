/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.ActualSecant
/-! # Original Q3 reciprocal and zeta parameters on the entire upper ray -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

noncomputable def upperRayLambda (p : ℝ) : ℝ :=
  (639/1000:ℝ)*((17/4:ℝ)/p)*(1+(9/100:ℝ)*(1-(17/4:ℝ)/p))

noncomputable def upperRayZeta (p : ℝ) : ℝ :=
  max 0 ((17/4:ℝ)*(639/1000:ℝ)-p*sharpReciprocal p)

theorem upperRay_h_parameters {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    0 < (17/4:ℝ)/p ∧ (17/4:ℝ)/p ≤ 1 ∧ p*((17/4:ℝ)/p)=(17/4:ℝ) := by
  have hp0 : 0 < p := by linarith only [hp]
  exact ⟨div_pos (by norm_num) hp0,(div_le_one hp0).mpr hp,
    by field_simp⟩

theorem upperRayLambda_growth {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    p*upperRayLambda p ≤ (17/4:ℝ)*(639/1000:ℝ)+(29/500:ℝ)*(p-(17/4:ℝ)) := by
  let h := (17/4:ℝ)/p
  have hh := upperRay_h_parameters hp
  have hph : p*h=(17/4:ℝ) := hh.2.2
  have hgain : (17/4:ℝ)*(639/1000:ℝ)*(9/100:ℝ) ≤ (29/500:ℝ)*p := by
    linarith only [hp]
  have hg := mul_le_mul_of_nonneg_right hgain (sub_nonneg.mpr hh.2.1)
  have he : p*upperRayLambda p =
      (17/4:ℝ)*(639/1000:ℝ)*(1+(9/100:ℝ)*(1-h)) := by
    unfold upperRayLambda
    change p*((639/1000:ℝ)*h*(1+(9/100:ℝ)*(1-h)))=_
    calc
      _ = (639/1000:ℝ)*(p*h)*(1+(9/100:ℝ)*(1-h)) := by ring
      _ = _ := by rw [hph];ring
  rw [he]
  nlinarith only [hg,hph]

theorem actual_upper_ray_lambda_growth {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    sharpReciprocal p ≤ upperRayLambda p ∧
    p*sharpReciprocal p ≤ (17/4:ℝ)*(639/1000:ℝ)+(29/500:ℝ)*(p-(17/4:ℝ)) := by
  have he : sharpReciprocal p ≤ upperRayLambda p := (sharp_upper_ray_envelope hp).1
  exact ⟨he,(mul_le_mul_of_nonneg_left he (by linarith only [hp])).trans
    (upperRayLambda_growth hp)⟩

theorem upperRayZeta_bounds {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    0 ≤ upperRayZeta p ∧ upperRayZeta p ≤ (3343/4000:ℝ) := by
  have h := sharp_upper_ray_p_lambda_gt hp
  exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith only [h])⟩

/-- The original large-S branch keeps the full quadratic envelope and every h in [0,1]. -/
theorem upperRayLambda_large_sum {h t : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (ht : 0 ≤ t) :
    (31/20:ℝ)-h*((3/20:ℝ)+(53/500:ℝ)*t) ≤
      1+(111/100:ℝ)*(1-(639/1000:ℝ)*h*(1+(9/100:ℝ)*(1-h))) := by
  have hht : 0 ≤ h*t := mul_nonneg hh0 ht
  nlinarith only [sq_nonneg (1-h),hh1,hht]

end HlawkaSchatten.AboveExponent.UpperRay
