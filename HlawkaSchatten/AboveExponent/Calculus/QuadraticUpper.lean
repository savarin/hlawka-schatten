/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The elementary quadratic upper estimate from an actual slope bound

Two mean-value monotonicity arguments retain both closed endpoints.
No integral remainder or point-selection oracle is used.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Calculus

/-- A second derivative bounded by K gives the original quadratic upper estimate. -/
theorem quadratic_upper_of_slope_bound {f g h : ℝ → ℝ} {K y : ℝ} (hy : 0 ≤ y)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) y, h x ≤ K) :
    f y ≤ f 0 + g 0 * y + (K / 2) * y ^ 2 := by
  let G := fun x : ℝ => g x - K * x
  have hG (x : ℝ) : HasDerivAt G (h x - K) x := by
    have hh := (hg x).sub ((hasDerivAt_id x).const_mul K)
    convert! hh using 1 <;> (try dsimp only [G]) <;> (try simp only [id_eq]) <;> ring
  have hGdiff : Differentiable ℝ G := fun x => (hG x).differentiableAt
  have hantiG : AntitoneOn G (Set.Icc 0 y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 y) hGdiff.continuous.continuousOn
      hGdiff.differentiableOn
    intro x hx
    rw [(hG x).deriv]
    exact sub_nonpos.mpr (hbound x (interior_subset hx))
  have hslope (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) y) : g x - g 0 - K * x ≤ 0 := by
    have hh := hantiG ⟨le_rfl, hy⟩ hx hx.1
    dsimp only [G] at hh
    nlinarith only [hh]
  let F := fun x : ℝ => f x - g 0 * x - (K / 2) * x ^ 2
  have hF (x : ℝ) : HasDerivAt F (g x - g 0 - K * x) x := by
    have hlinear := (hasDerivAt_id x).const_mul (g 0)
    have hquadratic := ((hasDerivAt_id x).pow 2).const_mul (K / 2)
    have hh := ((hf x).sub hlinear).sub hquadratic
    convert! hh using 1 <;> (try dsimp only [F]) <;> (try simp only [id_eq]) <;> ring
  have hFdiff : Differentiable ℝ F := fun x => (hF x).differentiableAt
  have hantiF : AntitoneOn F (Set.Icc 0 y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 y) hFdiff.continuous.continuousOn
      hFdiff.differentiableOn
    intro x hx
    rw [(hF x).deriv]
    exact hslope x (interior_subset hx)
  have hfinal := hantiF ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  dsimp only [F] at hfinal
  nlinarith only [hfinal]

end HlawkaSchatten.AboveExponent.Calculus
