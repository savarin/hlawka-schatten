/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Comparing the two angular endpoints of the large-pair bound

The assumptions are precisely the scalar parameter bounds established
before the original endpoint argument. No quotient or error is canceled.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The negative angular endpoint never exceeds the positive endpoint under the original bounds. -/
theorem largePair_angular_endpoint_sq {L0 U v κ η : ℝ}
    (hL0 : 0 < L0) (hU : 0 ≤ U) (hv : 0 ≤ v) (hvU : v ≤ 1 / 2)
    (hκ : (7 / 6 : ℝ) ≤ κ) (hη : 0 ≤ η) (hηU : η ≤ 17 / 10)
    (hprod : κ * η = 2) (hd : 0 < 1 - κ * v) (hUv : U ≤ v * L0) :
    (L0 + η * U) ^ 2 * (1 - κ * v) ^ 2 ≤
      (L0 - U) ^ 2 * (1 + 2 * η * v + 2 * v ^ 2) := by
  let A := η - 1 / 6
  have hv1 : 0 < 1 - v := by linarith
  have hgap : 0 ≤ L0 - U := by nlinarith only [hUv, hL0, hvU]
  have hAlo : -(1 / 6 : ℝ) ≤ A := by dsimp [A]; linarith
  have hAhi : A ≤ 23 / 15 := by dsimp [A]; linarith
  have hAabs : |A| ≤ 23 / 15 := abs_le.mpr ⟨by linarith, hAhi⟩
  have hAsq : A ^ 2 ≤ 8 / 3 := by
    have hh := (sq_le_sq₀ (abs_nonneg A) (by norm_num : (0 : ℝ) ≤ 23 / 15)).2 hAabs
    rw [sq_abs] at hh
    norm_num at hh
    linarith
  have h1A : 0 ≤ 1 + A * v := by
    have hh := mul_nonneg hv (sub_nonneg.mpr hAlo)
    nlinarith only [hh, hvU]
  have hshape : (1 + A * v) ^ 2 ≤ 1 + 2 * η * v + 2 * v ^ 2 := by
    have h0 := mul_nonneg (sub_nonneg.mpr hAsq) (sq_nonneg v)
    have h1 := mul_nonneg hv (sub_nonneg.mpr hvU)
    dsimp [A] at h0 h1 ⊢
    nlinarith only [h0, h1]
  have hlin : (1 - κ * v) * (1 + η * v) ≤ (1 - v) * (1 + A * v) := by
    have h0 := mul_nonneg (sub_nonneg.mpr hκ) hv
    have h1 := mul_nonneg (by dsimp [A]; linarith : 0 ≤ 2 - A) (sq_nonneg v)
    have he : (1 - v) * (1 + A * v) - (1 - κ * v) * (1 + η * v) =
        (κ - 7 / 6) * v + (2 - A) * v ^ 2 := by
      dsimp [A]
      nlinarith only [congrArg (fun z : ℝ => z * v ^ 2) hprod]
    linarith only [he, h0, h1]
  have hfrac : (L0 + η * U) * (1 - v) ≤ (L0 - U) * (1 + η * v) := by
    have hh := mul_nonneg (by linarith : 0 ≤ 1 + η) (sub_nonneg.mpr hUv)
    nlinarith only [hh]
  have hpaid : (1 - κ * v) * (L0 + η * U) ≤ (L0 - U) * (1 + A * v) := by
    have h0 := mul_le_mul_of_nonneg_left hfrac hd.le
    have h1 := mul_le_mul_of_nonneg_left hlin hgap
    apply (mul_le_mul_iff_left₀ hv1).mp
    nlinarith only [h0, h1]
  have hnonneg : 0 ≤ (1 - κ * v) * (L0 + η * U) := by positivity
  have hsq := pow_le_pow_left₀ hnonneg hpaid 2
  have hsecond := mul_le_mul_of_nonneg_left hshape (sq_nonneg (L0 - U))
  calc
    _ = ((1 - κ * v) * (L0 + η * U)) ^ 2 := by ring
    _ ≤ ((L0 - U) * (1 + A * v)) ^ 2 := hsq
    _ ≤ _ := by nlinarith only [hsecond]

end HlawkaSchatten.AboveExponent
