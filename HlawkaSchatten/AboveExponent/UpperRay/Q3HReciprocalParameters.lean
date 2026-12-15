/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.Q3ReciprocalParameters
/-! # Original Q3 bridge from h=p0/p to H=s0/(p-1), without an exponent derivative premise -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem upper_ray_H_parameters {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    0 < (13/4:ℝ)/(p-1) ∧ (13/4:ℝ)/(p-1) ≤ 1 := by
  have hs : 0 < p-1 := by linarith only [hp]
  exact ⟨div_pos (by norm_num) hs,(div_le_one hs).mpr (by linarith only [hp])⟩

/-- The exact slack is a nonnegative square, including the closed p=p0 endpoint. -/
theorem upper_ray_h_H_slack {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    (13/17:ℝ)*(1-(13/4:ℝ)/(p-1)) ≤ 1-(17/4:ℝ)/p := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs0 : 0 < p-1 := by linarith only [hp]
  have he : 1-(17/4:ℝ)/p-(13/17:ℝ)*(1-(13/4:ℝ)/(p-1))=
      (4/17:ℝ)*(p-(17/4:ℝ))^2/(p*(p-1)) := by
    field_simp
    <;> ring
  have hpos : 0 ≤ (4/17:ℝ)*(p-(17/4:ℝ))^2/(p*(p-1)) :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_pos hp0 hs0).le
  linarith only [he,hpos]

/-- Original .43 H-envelope follows from the already-paid STRONGER .58 h-envelope. -/
theorem sharp_upper_ray_reciprocal_H {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    sharpReciprocal p ≤ (639/1000:ℝ)-(43/100:ℝ)*(1-(13/4:ℝ)/(p-1)) := by
  have he := (sharp_upper_ray_envelope hp).2
  have hH := (upper_ray_H_parameters hp).2
  have hrel := upper_ray_h_H_slack hp
  linarith only [he,hH,hrel]

end HlawkaSchatten.AboveExponent.UpperRay
