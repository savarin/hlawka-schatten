/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.TProjectionConvexity
public import HlawkaSchatten.AboveExponent.Calculus.TProjectionAlgebra
public import Mathlib.Analysis.Convex.Jensen

/-!
# Original T projection endpoint score

The original nonnegative score coefficients and affine diagonal give
an endpoint maximum. No unit-row constraint is imposed after projection.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def tProjectionScore (s p : ℝ) (G C e : Fin 3 → ℝ) (diag H : ℝ) : ℝ :=
  (∑ j, (C j * tProjectionCurve s (G j) H + e j * tProjectionCurve s (G j) H ^ p)) - diag * H

/-- The original projection at the actual diagonal reconstructs its actual coordinate. -/
theorem tProjectionCurve_reconstruct {s h x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hr : h ^ s < 1) :
    tProjectionCurve s (tProjectedPower (h ^ s) (x ^ s)) h = x := by
  unfold tProjectionCurve
  rw [tProjectedPower_reconstruct hr, ← Real.rpow_mul hx,
    mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Every original T endpoint score is convex on the entire nonnegative diagonal ray. -/
theorem tProjectionScore_convex {s p diag : ℝ} {G C e : Fin 3 → ℝ}
    (hs : 1 ≤ s) (hp : 1 ≤ p) (hG : ∀ j, G j ∈ Set.Icc (0 : ℝ) 1)
    (hC : ∀ j, 0 ≤ C j) (he : ∀ j, 0 ≤ e j) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (tProjectionScore s p G C e diag) := by
  refine ⟨convex_Ici _, ?_⟩
  intro H hH K hK a b ha hb hab
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    add_le_add (mul_le_mul_of_nonneg_left
      (tProjectionCurve_convex_mix hs (hG j) hH hK ha hb hab) (hC j))
      (mul_le_mul_of_nonneg_left
        (tProjectionCurve_power_convex_mix hs hp (hG j) hH hK ha hb hab) (he j))
  have hright : (∑ j : Fin 3,
      (C j * (a * tProjectionCurve s (G j) H + b * tProjectionCurve s (G j) K) +
        e j * (a * tProjectionCurve s (G j) H ^ p + b * tProjectionCurve s (G j) K ^ p))) =
      a * (∑ j, (C j * tProjectionCurve s (G j) H + e j * tProjectionCurve s (G j) H ^ p)) +
        b * (∑ j, (C j * tProjectionCurve s (G j) K + e j * tProjectionCurve s (G j) K ^ p)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hright] at hsum
  simp only [tProjectionScore, smul_eq_mul]
  nlinarith only [hsum]

/-- On any original nonnegative closed projection interval the two endpoint scores suffice. -/
theorem tProjectionScore_le_endpoints {s p diag lo hi H : ℝ} {G C e : Fin 3 → ℝ}
    (hs : 1 ≤ s) (hp : 1 ≤ p) (hG : ∀ j, G j ∈ Set.Icc (0 : ℝ) 1)
    (hC : ∀ j, 0 ≤ C j) (he : ∀ j, 0 ≤ e j)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hH : H ∈ Set.Icc lo hi) :
    tProjectionScore s p G C e diag H ≤
      max (tProjectionScore s p G C e diag lo) (tProjectionScore s p G C e diag hi) :=
  (tProjectionScore_convex hs hp hG hC he).le_max_of_mem_Icc hlo hhi hH

/-- The original H=1 endpoint is exact, with no scalar supremum or new row budget. -/
theorem tProjectionScore_one {s p diag : ℝ} (G C e : Fin 3 → ℝ) :
    tProjectionScore s p G C e diag 1 = (∑ j, (C j + e j)) - diag := by
  have hc (j : Fin 3) : tProjectionCurve s (G j) 1 = 1 := by
    simp only [tProjectionCurve, Real.one_rpow]
    rw [show G j + (1 - G j) * 1 = (1 : ℝ) by ring, Real.one_rpow]
  simp only [tProjectionScore, hc, Real.one_rpow, mul_one]

end HlawkaSchatten.AboveExponent
