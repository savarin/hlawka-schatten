/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith
/-! # Original inverse-power endpoint comparison on a whole positive rectangle -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

/-- Convexity of a nonpositive real power on its true positive-base domain. -/
theorem convexOn_positive_rpow_nonpos {q : ℝ} (hq : q ≤ 0) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x^q) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y : ℝ => y^q) (q*x^(q-1)) x := by
    convert! (hasDerivAt_id x).rpow_const (p:=q) (Or.inl hx.ne') using 1 <;> simp
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi (0:ℝ))
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(hd x (interior_subset hx)).deriv,(hd y (interior_subset hy)).deriv]
    exact mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow_of_nonpos (interior_subset hx) hxy (by linarith only [hq])) hq

noncomputable def inversePowerScore (q a b c d V t : ℝ) : ℝ :=
  a*V+(b*t+c)-d*V^q

theorem inversePowerScore_concave_first {q d : ℝ} (hq : q ≤ 0) (hd : 0 ≤ d) (a b c t : ℝ) :
    ConcaveOn ℝ (Ioi 0) (fun V => inversePowerScore q a b c d V t) := by
  refine ⟨convex_Ioi (0:ℝ),?_⟩
  intro x hx y hy u v hu hv huv
  have hp := (convexOn_positive_rpow_nonpos hq).2 hx hy hu hv huv
  simp only [smul_eq_mul] at hp ⊢
  have hm := mul_le_mul_of_nonneg_left hp hd
  have hc := congrArg (fun r : ℝ => r*(b*t+c)) huv
  unfold inversePowerScore
  nlinarith only [hm,hc]

/-- Four explicit corners pay the whole closed rectangle; no selected subregion or machine subdivision is used. -/
theorem inversePowerScore_rectangle_nonneg {q a b c d V0 V1 t0 t1 V t : ℝ}
    (hq : q ≤ 0) (hd : 0 ≤ d) (hV0 : 0 < V0)
    (hV : V ∈ Icc V0 V1) (ht : t ∈ Icc t0 t1)
    (h00 : 0 ≤ inversePowerScore q a b c d V0 t0)
    (h01 : 0 ≤ inversePowerScore q a b c d V0 t1)
    (h10 : 0 ≤ inversePowerScore q a b c d V1 t0)
    (h11 : 0 ≤ inversePowerScore q a b c d V1 t1) :
    0 ≤ inversePowerScore q a b c d V t := by
  have hVV : V0 ≤ V1 := hV.1.trans hV.2
  have htt : t0 ≤ t1 := ht.1.trans ht.2
  have hV1 : 0 < V1 := hV0.trans_le hVV
  have hct (W : ℝ) : ConcaveOn ℝ (Icc t0 t1) (fun s => inversePowerScore q a b c d W s) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul]
    have hc := congrArg (fun r : ℝ => r*(a*W+c-d*W^q)) huv
    unfold inversePowerScore
    nlinarith only [hc]
  have hleft := (le_min h00 h01).trans
    ((hct V0).min_le_of_mem_Icc (show t0∈Icc t0 t1 from ⟨le_rfl,htt⟩)
      (show t1∈Icc t0 t1 from ⟨htt,le_rfl⟩) ht)
  have hright := (le_min h10 h11).trans
    ((hct V1).min_le_of_mem_Icc (show t0∈Icc t0 t1 from ⟨le_rfl,htt⟩)
      (show t1∈Icc t0 t1 from ⟨htt,le_rfl⟩) ht)
  exact (le_min hleft hright).trans
    ((inversePowerScore_concave_first hq hd a b c t).min_le_of_mem_Icc hV0 hV1 hV)

end HlawkaSchatten.AboveExponent.UpperRay
