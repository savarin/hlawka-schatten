/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTSideClipping

/-!
# The original two separately capped deficits retain the joint angular weight

The same h,v,N and exponent bound are used on both sides. No independent
norm budget or uncomputed finite comparison replaces the actual joint lower bound.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem twice_min {v N B : ℝ} :
    2 * min (v / 2) ((N / 2) / B) = min v (N / B) := by
  rcases le_total (v / 2) ((N / 2) / B) with h | h
  · have hh : v ≤ N / B := by
      have hs := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
      convert! hs using 1 <;> ring
    rw [min_eq_left h, min_eq_left hh]
    ring
  · have hh : N / B ≤ v := by
      have hs := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
      convert! hs using 1 <;> ring
    rw [min_eq_right h, min_eq_right hh]
    ring

/-- The exact original joint lower bound pays the sum of both capped weights, with its domains. -/
theorem oneT_clipped_joint_weights {s U h v N z J J' : ℝ} (hsU : s ≤ U)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (hN0 : 0 ≤ N) (hJ : 0 ≤ J) (hJ' : 0 ≤ J')
    (hN : N ≤ 2 * h / (3 : ℝ) ^ (U - 1))
    (hjoint : 2 / ((3 : ℝ) ^ (s - 1) * (1 + 2 * z ^ 2 / 3)) ≤ J + J') :
    let w := min (v / 2) ((N / 2) / (1 + 2 * z ^ 2 / 3))
    0 ≤ w ∧ w ≤ v / 2 ∧ 2 * w ≤ min v (h * J) + min v (h * J') := by
  let B := 1 + 2 * z ^ 2 / 3
  let A := (3 : ℝ) ^ (s - 1)
  let A' := (3 : ℝ) ^ (U - 1)
  let w := min (v / 2) ((N / 2) / B)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hAA : A ≤ A' := Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_right hsU 1)
  have hnum : 0 ≤ 2 * h := mul_nonneg (by norm_num) hh
  have hNatS : N ≤ 2 * h / A := hN.trans (div_le_div_of_nonneg_left hnum hA hAA)
  have hpaid : N / B ≤ h * (J + J') := by
    calc
      _ ≤ (2 * h / A) / B := (div_le_div_iff_of_pos_right hB).mpr hNatS
      _ = h * (2 / (A * B)) := by field_simp [hA.ne', hB.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hjoint hh
  have hmin : min v (N / B) ≤ min v (h * (J + J')) := min_le_min le_rfl hpaid
  have hcaps := oneT_min_cap_add hv (mul_nonneg hh hJ) (mul_nonneg hh hJ')
  rw [← mul_add] at hcaps
  have hw0 : 0 ≤ w := le_min (by positivity) (div_nonneg (by positivity) hB.le)
  refine ⟨hw0, min_le_left _ _, ?_⟩
  change 2 * min (v / 2) ((N / 2) / B) ≤ _
  rw [twice_min]
  exact hmin.trans hcaps

end HlawkaSchatten.AboveExponent
