/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedPhysicalEndpoints
/-! # The original common coordinate coefficients are below both physical endpoint coefficients -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536
noncomputable def projectedDiagonal (B : Fin 503 → RatBounds) : ℝ := min (lo B 235) (lo B 370)
noncomputable def projectedOther (B : Fin 503 → RatBounds) : ℝ := min (lo B 242) (lo B 377)
noncomputable def projectedTotal (B : Fin 503 → RatBounds) : ℝ := lo B 495

theorem original_input_coefficient0 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (i m : Fin 3) :
    let B := actualBounds nodes
    (if m=i then projectedDiagonal B else projectedOther B) ≤
      ((2-mu)*selected0 B/(19/50 : ℝ))*(positiveReferenceUnit p tau i m)^(p-2) := by
  let B := actualBounds nodes
  have hd := bound_235 thetaQ p tau mu hinputs hcheck hshape
  have ho := bound_242 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 235 < 503)] at hd
  rw [boundsAt_take nodes (by decide : 242 < 503)] at ho
  by_cases hm : m=i
  · change (if m=i then projectedDiagonal B else projectedOther B) ≤ _
    simp only [positiveReferenceUnit, if_pos hm]
    change min (lo B 235) (lo B 370) ≤ ((2-mu)*selected0 B/(19/50 : ℝ))*(normalizedModel p tau mu).d^(p-2)
    refine (min_le_left _ _).trans (hd.1.trans_eq ?_)
    change ((2-mu)/(19/50 : ℝ))*selected0 B*(normalizedModel p tau mu).d^(p-2) = _
    ring
  · change (if m=i then projectedDiagonal B else projectedOther B) ≤ _
    simp only [positiveReferenceUnit, if_neg hm]
    change min (lo B 242) (lo B 377) ≤ ((2-mu)*selected0 B/(19/50 : ℝ))*(normalizedModel p tau mu).u^(p-2)
    refine (min_le_left _ _).trans (ho.1.trans_eq ?_)
    change ((2-mu)/(19/50 : ℝ))*selected0 B*(normalizedModel p tau mu).u^(p-2) = _
    ring

theorem original_input_coefficient1 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (i m : Fin 3) :
    let B := actualBounds nodes
    (if m=i then projectedDiagonal B else projectedOther B) ≤
      ((2-mu)*selected1 B/(1 : ℝ))*(positiveReferenceUnit p tau i m)^(p-2) := by
  let B := actualBounds nodes
  have hd := bound_370 thetaQ p tau mu hinputs hcheck hshape
  have ho := bound_377 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 370 < 503)] at hd
  rw [boundsAt_take nodes (by decide : 377 < 503)] at ho
  by_cases hm : m=i
  · change (if m=i then projectedDiagonal B else projectedOther B) ≤ _
    simp only [positiveReferenceUnit, if_pos hm]
    change min (lo B 235) (lo B 370) ≤ ((2-mu)*selected1 B/(1 : ℝ))*(normalizedModel p tau mu).d^(p-2)
    refine (min_le_right _ _).trans (hd.1.trans_eq ?_)
    change (2-mu)*selected1 B*(normalizedModel p tau mu).d^(p-2) = _
    ring
  · change (if m=i then projectedDiagonal B else projectedOther B) ≤ _
    simp only [positiveReferenceUnit, if_neg hm]
    change min (lo B 242) (lo B 377) ≤ ((2-mu)*selected1 B/(1 : ℝ))*(normalizedModel p tau mu).u^(p-2)
    refine (min_le_right _ _).trans (ho.1.trans_eq ?_)
    change (2-mu)*selected1 B*(normalizedModel p tau mu).u^(p-2) = _
    ring

theorem original_total_coefficient {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true) :
    projectedTotal (actualBounds nodes) ≤ mu*selected2 (actualBounds nodes)*(normalizedModel p tau mu).a^(p-2) := by
  have h := bound_495 thetaQ p tau mu hinputs hcheck hshape
  rw [boundsAt_take nodes (by decide : 495 < 503)] at h
  exact h.1

theorem original_common_coefficients_positive {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨22,498⟩,⟨23,501⟩,⟨24,502⟩] : List NamedGuard), g ∈ guards) :
    0 < projectedDiagonal (actualBounds nodes) ∧ 0 < projectedOther (actualBounds nodes) ∧
      0 < projectedTotal (actualBounds nodes) := by
  have hd := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨22,498⟩ (hrequired _ (by simp)) (by decide : 498 < 503)
  have ho := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨23,501⟩ (hrequired _ (by simp)) (by decide : 501 < 503)
  have hw := projected_guard_value thetaQ p tau mu hinputs hcheck hshape
    ⟨24,502⟩ (hrequired _ (by simp)) (by decide : 502 < 503)
  change 0 < v498 (actualBounds nodes) thetaQ p tau mu at hd
  change 0 < v501 (actualBounds nodes) thetaQ p tau mu at ho
  change 0 < v502 (actualBounds nodes) thetaQ p tau mu at hw
  rw [model_498] at hd
  rw [model_501] at ho
  rw [model_502] at hw
  exact ⟨hd, ho, hw⟩
end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
