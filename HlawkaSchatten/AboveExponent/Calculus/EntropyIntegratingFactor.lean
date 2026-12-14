/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.EntropyDriftBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An integrating factor with an explicit quadratic antiderivative

This generic differential lemma does not assert the entropy hypotheses.
The actual fixed-vector application discharges them separately.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- A closed-interval differential bound gives the precise affine-integrand estimate. -/
theorem integratingFactor_quadratic_bound {c h B D N : ℝ} {g g' : ℝ → ℝ}
    (hh : 0 ≤ h) (hg : ∀ z ∈ Set.Icc 0 h, HasDerivAt g (g' z) z)
    (hzero : 0 ≤ g 0)
    (hlower : ∀ z ∈ Set.Icc 0 h,
      -(Real.exp (c * h) * N * (B + D * z)) ≤
        Real.exp (c * (z - h)) * (g' z + c * g z)) :
    -g h ≤ Real.exp (c * h) * N * (B * h + D / 2 * h ^ 2) := by
  let E := Real.exp (c * h) * N
  let f : ℝ → ℝ := fun z => Real.exp (c * (z - h)) * g z + E * (B * z + D / 2 * z ^ 2)
  let f' : ℝ → ℝ := fun z => Real.exp (c * (z - h)) * (g' z + c * g z) + E * (B + D * z)
  have hd (z : ℝ) (hz : z ∈ Set.Icc 0 h) : HasDerivAt f (f' z) z := by
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (c * (t - h)))
        (Real.exp (c * (z - h)) * c) z := by
      convert! (((hasDerivAt_id z).sub_const h).const_mul c).exp using 1 <;>
        simp only [id_eq, mul_one]
    have hpoly : HasDerivAt (fun t : ℝ => B * t + D / 2 * t ^ 2) (B + D * z) z := by
      convert! (((hasDerivAt_id z).const_mul B).add
        (((hasDerivAt_id z).pow 2).const_mul (D / 2))) using 1 <;>
        simp only [id_eq, mul_one, Nat.cast_ofNat, pow_one]
      ring
    have hs := (hexp.mul (hg z hz)).add (hpoly.const_mul E)
    convert! hs using 1
    dsimp only [f', E]
    ring
  have hc : ContinuousOn f (Set.Icc 0 h) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 h) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) h) hc
    · intro z hz
      exact (hd z (interior_subset hz)).hasDerivWithinAt
    · intro z hz
      dsimp only [f', E]
      have hn := hlower z (interior_subset hz)
      linarith only [hn]
  have h0 : 0 ≤ f 0 := by
    simp only [f, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact mul_nonneg (Real.exp_pos _).le hzero
  have hlast := h0.trans (hmono ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh)
  have he : f h = g h + E * (B * h + D / 2 * h ^ 2) := by
    simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul]
  rw [he] at hlast
  dsimp only [E] at hlast
  linarith only [hlast]

end HlawkaSchatten.AboveExponent
