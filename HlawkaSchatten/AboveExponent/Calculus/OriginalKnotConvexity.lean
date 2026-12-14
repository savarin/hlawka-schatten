/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Original support convexity in reciprocal exponent

The original capped total term is constant above one. Zero scalar
entries remain valid on the positive reciprocal-exponent interval.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem positive_mix {a b x y tau : ℝ} (htau : 0 < tau)
    (hx : tau ≤ x) (hy : tau ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < a * x + b * y := by
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have he : a * tau + b * tau = tau := by rw [← add_mul, hab, one_mul]
  linarith only [h1, h2, he, htau]

/-- Original scalar powers are convex on every strictly positive reciprocal-exponent interval. -/
theorem original_power_exponent_convex {Y tau : ℝ} (hY : 0 ≤ Y) (htau : 0 < tau) :
    ConvexOn ℝ (Set.Ici tau) (fun t : ℝ => Y ^ t) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x := htau.trans_le hx
  have hy0 : 0 < y := htau.trans_le hy
  have hm0 := positive_mix htau hx hy ha hb hab
  by_cases hzero : Y = 0
  · simp only [hzero, smul_eq_mul, Real.zero_rpow hx0.ne', Real.zero_rpow hy0.ne',
      Real.zero_rpow hm0.ne', mul_zero, add_zero, le_refl]
  · exact (convexOn_rpow_left (lt_of_le_of_ne hY (Ne.symm hzero))).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- The original capped bonus is convex; ratios above one give an actual constant, not a power. -/
theorem original_capped_power_exponent_convex {Y tau : ℝ} (hY : 0 ≤ Y) (htau : 0 < tau) :
    ConvexOn ℝ (Set.Ici tau) (fun t : ℝ => min 1 (Y ^ (1 + t))) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x := htau.trans_le hx
  have hy0 : 0 < y := htau.trans_le hy
  have hm0 := positive_mix htau hx hy ha hb hab
  have hx1 : 0 ≤ 1 + x := by linarith only [hx0]
  have hy1 : 0 ≤ 1 + y := by linarith only [hy0]
  have hm1 : 0 ≤ 1 + (a * x + b * y) := by linarith only [hm0]
  simp only [smul_eq_mul]
  by_cases hY1 : Y ≤ 1
  · rw [min_eq_right (Real.rpow_le_one hY hY1 hm1),
      min_eq_right (Real.rpow_le_one hY hY1 hx1),
      min_eq_right (Real.rpow_le_one hY hY1 hy1)]
    have hmix := (original_power_exponent_convex hY
      (by linarith only [htau] : 0 < 1 + tau)).2
      (show (1 + x : ℝ) ∈ Set.Ici (1 + tau) by change 1 + tau ≤ 1 + x; exact add_le_add le_rfl hx)
      (show (1 + y : ℝ) ∈ Set.Ici (1 + tau) by change 1 + tau ≤ 1 + y; exact add_le_add le_rfl hy) ha hb hab
    simp only [smul_eq_mul] at hmix
    have he : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
      linarith only [hab]
    rwa [he] at hmix
  · have hYge : 1 ≤ Y := (lt_of_not_ge hY1).le
    rw [min_eq_left (Real.one_le_rpow hYge hm1),
      min_eq_left (Real.one_le_rpow hYge hx1),
      min_eq_left (Real.one_le_rpow hYge hy1)]
    linarith only [hab]

/-- The complete original scalar supported functional has convex reciprocal-exponent dependence. -/
theorem original_scalar_support_exponent_convex {Y tau C e alpha beta : ℝ}
    (hY : 0 ≤ Y) (htau : 0 < tau) (hC : 0 ≤ C) (he : 0 ≤ e) :
    ConvexOn ℝ (Set.Ici tau)
      (fun t : ℝ => C * Y ^ t - (alpha * t + beta) * Y + e * min 1 (Y ^ (1 + t))) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hpower := (original_power_exponent_convex hY htau).2 hx hy ha hb hab
  have hcap := (original_capped_power_exponent_convex hY htau).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hpower hcap ⊢
  have h1 := mul_le_mul_of_nonneg_left hpower hC
  have h2 := mul_le_mul_of_nonneg_left hcap he
  have hid := congrArg (fun v : ℝ => beta * Y * v) hab
  nlinarith only [h1, h2, hid]

end HlawkaSchatten.AboveExponent
