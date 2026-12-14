/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.LogTangentQuadratic
public import Mathlib.Analysis.MeanInequalities

/-! # Original weighted arithmetic--geometric interpolation fee -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- Exact two-point variance, with the original positive lower scale. -/
theorem weighted_variance_two {a b h H m : ℝ} (hab : a + b = 1) (hm : m ≠ 0) :
    a * ((h - (a*h+b*H))^2 / (2*m)) + b * ((H - (a*h+b*H))^2 / (2*m)) =
      a*b*(h-H)^2/(2*m) := by
  rw [show b = 1-a by linarith only [hab]]
  field_simp [hm] <;> ring

/-- The original weighted mean loss, before discarding the mixing weights. -/
theorem weighted_mean_loss_exact {a b h H m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hm : 0 < m) (hmh : m ≤ h) (hmH : m ≤ H) :
    a*h+b*H - h^a*H^b ≤ a*b*(h-H)^2/(2*m) := by
  let W := a*h+b*H
  let G := h^a*H^b
  have hh : 0 < h := hm.trans_le hmh
  have hH : 0 < H := hm.trans_le hmH
  have hWm : m ≤ W := by
    calc
      m = a*m+b*m := by nlinarith [hab]
      _ ≤ a*h+b*H := add_le_add (mul_le_mul_of_nonneg_left hmh ha)
        (mul_le_mul_of_nonneg_left hmH hb)
  have hW : 0 < W := hm.trans_le hWm
  have hG : 0 < G := mul_pos (Real.rpow_pos_of_pos hh a) (Real.rpow_pos_of_pos hH b)
  have hlogG : Real.log G = a*Real.log h+b*Real.log H := by
    dsimp only [G]
    rw [Real.log_mul (Real.rpow_pos_of_pos hh a).ne'
      (Real.rpow_pos_of_pos hH b).ne', Real.log_rpow hh, Real.log_rpow hH]
  have hj := Real.log_le_sub_one_of_pos (div_pos hG hW)
  rw [Real.log_div hG.ne' hW.ne', hlogG] at hj
  have hjm := mul_le_mul_of_nonneg_left hj hW.le
  have hratio : W*(G/W-1) = G-W := by field_simp
  rw [hratio] at hjm
  have hhbound := log_tangent_quadratic_upper hm hWm hmh
  have hHbound := log_tangent_quadratic_upper hm hWm hmH
  have hv := add_le_add (mul_le_mul_of_nonneg_left hhbound ha)
    (mul_le_mul_of_nonneg_left hHbound hb)
  have heq : a*((h-W)^2/(2*m))+b*((H-W)^2/(2*m)) = a*b*(h-H)^2/(2*m) :=
    weighted_variance_two hab hm.ne'
  rw [heq] at hv
  change W-G ≤ a*b*(h-H)^2/(2*m)
  have hwcancel : a*(h-W)+b*(H-W)=0 := by dsimp only [W]; nlinarith [hab]
  have hmean : a*(h-W-W*(Real.log h-Real.log W)) +
      b*(H-W-W*(Real.log H-Real.log W)) =
      -W*(a*Real.log h+b*Real.log H-Real.log W) := by
    calc
      _ = (a*(h-W)+b*(H-W)) - W*(a*Real.log h+b*Real.log H-Real.log W) +
          W*(a+b-1)*Real.log W := by ring
      _ = _ := by rw [hwcancel, hab]; ring
  rw [hmean] at hv
  linarith only [hjm, hv]

/-- Original bound (3): no replacement of the coefficient 1/(8 min(h,H)). -/
theorem weighted_mean_loss_original {a b h H : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hh : 0 < h) (hH : 0 < H) :
    a*h+b*H - h^a*H^b ≤ (h-H)^2/(8*min h H) := by
  have hm : 0 < min h H := lt_min hh hH
  have hf := weighted_mean_loss_exact ha hb hab hm (min_le_left _ _) (min_le_right _ _)
  have hab4 : a*b ≤ 1/4 := by nlinarith [sq_nonneg (a-b)]
  have hr := mul_le_mul_of_nonneg_right hab4 (sq_nonneg (h-H))
  have hr' := div_le_div_of_nonneg_right hr (by positivity : 0 ≤ 2*min h H)
  have heq : (1/4:ℝ)*(h-H)^2/(2*min h H) = (h-H)^2/(8*min h H) := by ring
  exact hf.trans (by simpa only [heq] using hr')

end HlawkaSchatten.AboveExponent
