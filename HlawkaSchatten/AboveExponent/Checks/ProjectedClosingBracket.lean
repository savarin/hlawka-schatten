/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.AlignmentLower
public import HlawkaSchatten.AboveExponent.Checks.ProjectedGuardSoundness

/-! # The original strict source guard pays the actual closing bracket -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536

theorem model_120 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v120 B thetaQ p tau mu = 3*(19/50 : ℝ)-1+
      (thetaQ : ℝ)*(3*(normalizedModel p tau mu).nStar*(normalizedModel p tau mu).d-1) := by
  norm_num [v120, v119, v118, v117, v116, v115, v114, v113, v112, v111, v110, v109,
    v108, v107, v106, v105, v104, v103, base_47, base_56]
  <;> ring_nf <;> simp

theorem original_closing_bracket {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hG : (⟨40,120⟩ : NamedGuard) ∈ guards) (hp : 2 < p)
    (ht : tau ∈ Ioo (1/2 : ℝ) 1) (htheta : 0 ≤ (thetaQ : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m) :
    0 < inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)-1+
      (thetaQ : ℝ)*comparisonAlignment p X (cyclicReference p tau) := by
  have hg := projected_guard_value thetaQ p tau mu hinputs hcheck hshape ⟨40,120⟩ hG (by decide)
  change guardHolds 40 (v120 (actualBounds nodes) thetaQ p tau mu) at hg
  have hpos : 0 < v120 (actualBounds nodes) thetaQ p tau mu := by
    simpa only [guardHolds, (show guardStrict (40 : Fin 43) = true by decide), ite_true] using hg
  rw [model_120] at hpos
  have halign := actual_cyclic_alignment_lower hp ht X hdiag hother
  have hm := mul_le_mul_of_nonneg_left halign htheta
  have hsum := add_le_add (add_le_add (hN 0) (hN 1)) (hN 2)
  change (19/50 : ℝ)+(19/50)+(19/50) ≤
    lpNorm p (X.inputs 0)+lpNorm p (X.inputs 1)+lpNorm p (X.inputs 2) at hsum
  change 3*(normalizedModel p tau mu).nStar*(normalizedModel p tau mu).d-1 ≤
    comparisonAlignment p X (cyclicReference p tau) at halign
  change (thetaQ : ℝ)*(3*(normalizedModel p tau mu).nStar*(normalizedModel p tau mu).d-1) ≤
    (thetaQ : ℝ)*comparisonAlignment p X (cyclicReference p tau) at hm
  unfold inputSizeSum
  linarith only [hpos, hm, hsum]

end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
