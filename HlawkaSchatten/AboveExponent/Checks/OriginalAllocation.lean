/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedCommonCoefficients
public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointPaymentsV2
public import HlawkaSchatten.AboveExponent.Geometry.Projection

/-! # The original frozen D allocation pays the actual cyclic projection parameters -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

theorem original_allocation {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hpaid : ProjectedEndpointTemplate.Payments (ProjectedEndpointTemplate.actualBounds nodes) thetaQ Dq p tau)
    (ht0 : 0 < tau) (ht1 : tau ≤ 1) :
    let B := actualBounds nodes
    let F := ProjectedEndpointTemplate.actualBounds nodes
    1/projectedDiagonal B + tau^2/(2*projectedOther B) ≤ (Dq : ℝ) ∧
      (1+2*(normalizedModel p tau mu).r)^2/(Dq : ℝ)+ProjectedEndpointTemplate.fixedM F Dq ≤
        2*projectedOther B ∧
      projectionCoefficient (Dq : ℝ) (ProjectedEndpointTemplate.fixedM F Dq) (projectedTotal B) =
        ProjectedEndpointTemplate.fixedZ F Dq := by
  let B := actualBounds nodes
  let F := ProjectedEndpointTemplate.actualBounds nodes
  have hr := projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have ht := contains_at hr 1 (by change 1 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 1) tau at ht
  rw [boundsAt_take nodes (by decide : 1 < 503)] at ht
  have hh := contains_at hr 74 (by change 74 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 74) (EndpointNormalizedModel541.v74 p tau mu) at hh
  have hh74 : EndpointNormalizedModel541.v74 p tau mu = (normalizedModel p tau mu).h := by
    simpa only [EndpointNormalizedModel541.interpretedModel] using
      congrArg RealNormalizedRoots.h (EndpointNormalizedModel541.normalized_model p tau mu)
  rw [boundsAt_take nodes (by decide : 74 < 503), hh74] at hh
  have ht2 : tau^2 ≤ ((boundsAt nodes 1).hi : ℝ)^2 := pow_le_pow_left₀ ht0.le ht.2 2
  have hh0 : 0 ≤ (normalizedModel p tau mu).h := by
    change 0 ≤ 1+2*((1-tau)/2)
    linarith only [ht1]
  have hh2 : ((normalizedModel p tau mu).h)^2 ≤ ((boundsAt nodes 74).hi : ℝ)^2 :=
    pow_le_pow_left₀ hh0 hh.2 2
  have htdiv := div_le_div_of_nonneg_right ht2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpaid.co_pos.le)
  have hhdiv := div_le_div_of_nonneg_right hh2 hpaid.D_pos.le
  have hadd := add_le_add (le_refl (1/projectedDiagonal B)) htdiv
  refine ⟨hadd.trans hpaid.D0_le, ?_, rfl⟩
  change (normalizedModel p tau mu).h^2/(Dq : ℝ)+
    (2*ProjectedEndpointTemplate.co F-(ProjectedEndpointTemplate.hi F 74)^2/(Dq : ℝ)) ≤
      2*ProjectedEndpointTemplate.co F
  change (normalizedModel p tau mu).h^2/(Dq : ℝ) ≤
    (ProjectedEndpointTemplate.hi F 74)^2/(Dq : ℝ) at hhdiv
  linarith only [hhdiv]

end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
