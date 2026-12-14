/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedRootSoundness

/-! # Every original named guard controls its actual projected-prefix value -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame

set_option maxRecDepth 65536

theorem projected_guard_lower {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck I nodes guards = true) (label : Fin 43) (i : Fin 503)
    (hg : (⟨label, i.val⟩ : NamedGuard) ∈ guards) :
    guardHolds label (lo (actualBounds nodes) i) := by
  exact checked_guard_lower hcheck ⟨label, i.val⟩ hg

theorem projected_guard_value {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (g : NamedGuard) (hg : g ∈ guards) (hi : g.node < 503) :
    guardHolds g.label ((values (actualBounds nodes) thetaQ p tau mu).getD g.node 0) := by
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr g.node (by change g.node < 503; exact hi)
  rw [boundsAt_take nodes hi] at hb
  have hsign := checked_guard_lower hcheck g hg
  change guardHolds g.label ((boundsAt nodes g.node).lo : ℝ) at hsign
  cases hs : guardStrict g.label with
  | false =>
      have hh : (0 : ℝ) ≤ (boundsAt nodes g.node).lo := by
        simpa only [guardHolds, hs, Bool.false_eq_true, ite_false] using hsign
      simpa only [guardHolds, hs, Bool.false_eq_true, ite_false] using hh.trans hb.1
  | true =>
      have hh : (0 : ℝ) < (boundsAt nodes g.node).lo := by
        simpa only [guardHolds, hs, ite_true] using hsign
      simpa only [guardHolds, hs, ite_true] using hh.trans_le hb.1

end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
