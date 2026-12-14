/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairMonotonic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The original positive reverse response propagates across the closed chart -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set

/-- No reverse-response positivity or monotonicity oracle is needed away from Q. -/
theorem largePairR_uniform {p r C κ Q V T : ℝ}
    (hp : 2 ≤ p) (hr : 0 ≤ r) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p))
    (hQ : 0 < Q) (hV1 : V < 1) (hQT : Q ≤ T) (hTV : T ≤ V)
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * Q ^ (p - 1))
    (hRQ : 0 < largePairR p r C κ Q) :
    largePairR p r C κ Q ≤ largePairR p r C κ T ∧ 0 < largePairR p r C κ T := by
  have hp0 : 0 < p := by linarith only [hp]
  have hdiff {x : ℝ} (hx : x ∈ Icc Q V) : DifferentiableAt ℝ (largePairR p r C κ) x :=
    (hasDerivAt_largePairR (r := r) (C := C) (κ := κ) hp0
      (lt_of_lt_of_le hQ hx.1) (lt_of_le_of_lt hx.2 hV1)).differentiableAt
  have hm : MonotoneOn (largePairR p r C κ) (Icc Q V) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc Q V)
      (fun x hx => (hdiff hx).continuousAt.continuousWithinAt)
      (fun x hx => (hdiff (interior_subset hx)).differentiableWithinAt)
    intro x hx
    have hh := interior_subset hx
    exact largePairR_deriv_nonneg hp hr hC hκ hCeq hQ.le
      (lt_of_lt_of_le hQ hh.1) (lt_of_le_of_lt hh.2 hV1) hh.1 hguard
  have hh := hm ⟨le_rfl, hQT.trans hTV⟩ ⟨hQT, hTV⟩ hQT
  exact ⟨hh, lt_of_lt_of_le hRQ hh⟩

end HlawkaSchatten.AboveExponent
