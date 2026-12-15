/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectUpperConditions
public import HlawkaSchatten.AboveExponent.Checks.DirectAllocation
public import HlawkaSchatten.AboveExponent.Comparison.ReferencePairBinding

/-! # The original upper finite payments pay the actual common pair coefficient -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate NormalizedModelFrame
set_option maxRecDepth 65536

theorem upper_paid_allocation {nodes : List Node} {thetaQ Dq : ℚ} {p tau : ℝ}
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau) :
    1/DirectCoefficientTemplate.directDiagonal (DirectCoefficientTemplate.actualBounds nodes)+
      (DirectCoefficientTemplate.hi (DirectCoefficientTemplate.actualBounds nodes) 1)^2/
        (2*DirectCoefficientTemplate.directOther (DirectCoefficientTemplate.actualBounds nodes)) ≤ (Dq : ℝ) ∧
      0 < DirectCoefficientTemplate.directFixedM (DirectCoefficientTemplate.actualBounds nodes) Dq ∧
      0 < DirectCoefficientTemplate.directFixedZ (DirectCoefficientTemplate.actualBounds nodes) Dq := by
  exact ⟨hpaid.D0_le,hpaid.M_pos,hpaid.Z_pos⟩

theorem original_upper_pair_length_floor {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true) :
    lo (actualBounds nodes) 68 ≤ (normalizedModel p tau 0).PStar := by
  have hr := endpoint_values_enclosed thetaQ Dq p tau mu hinputs hcheck hshape
  have hb := contains_at hr 68 (by change 68 < 1083; decide)
  change Contains (boundsAt nodes 68) (EndpointNormalizedModel541.v68 p tau mu) at hb
  have he : EndpointNormalizedModel541.v68 p tau mu = (normalizedModel p tau mu).PStar := by
    simpa only [EndpointNormalizedModel541.interpretedModel] using
      congrArg RealNormalizedRoots.PStar (EndpointNormalizedModel541.normalized_model p tau mu)
  rw [he] at hb
  exact hb.1

theorem original_upper_scalar_payments {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hp34 : (17/5 : ℝ) ≤ p) (ht : tau ∈ Ioo (1/2 : ℝ) 1)
    (htheta : 0 < (thetaQ : ℝ)) :
    smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10)/
      (normalizedModel p tau 0).PStar ≤
        4*(thetaQ : ℝ)*DirectCoefficientTemplate.directFixedZ (DirectCoefficientTemplate.actualBounds nodes) Dq ∧
      max (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (3/10))
        (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (7/10))/
          (normalizedModel p tau 0).PStar ≤
            4*(thetaQ : ℝ)*DirectCoefficientTemplate.directFixedZ (DirectCoefficientTemplate.actualBounds nodes) Dq := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau 0
  have hp2 : 2 < p := by linarith only [hp34]
  have hm : 0 < cy.PStar := by
    rw [normalized_reference_pair_length hp2 ht]
    exact (cyclicReference_norms hp2 ht).2.2.1
  have hf := original_upper_pair_length_floor thetaQ Dq p tau mu hinputs hcheck hshape
  have hz : 0 < fixedZ B Dq := hpaid.Z_pos
  have hmul := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 4*(thetaQ : ℝ)*fixedZ B Dq)
  have hgoal : fixedGoal B thetaQ Dq ≤ 4*(thetaQ : ℝ)*cy.PStar*fixedZ B Dq := by
    change 4*(thetaQ : ℝ)*lo B 68*fixedZ B Dq ≤ 4*(thetaQ : ℝ)*cy.PStar*fixedZ B Dq
    change 4*(thetaQ : ℝ)*fixedZ B Dq*lo B 68 ≤ 4*(thetaQ : ℝ)*fixedZ B Dq*cy.PStar at hmul
    nlinarith only [hmul]
  have hs := hpaid.small_strict.le.trans hgoal
  have hl := hpaid.large_strict.le.trans hgoal
  rw [ProjectedEndpointTemplate.endpointValue_eq_largePairK1 p tau (3/10) ht.2.le (by norm_num),
    ProjectedEndpointTemplate.endpointValue_eq_largePairK1 p tau (7/10) ht.2.le (by norm_num)] at hl
  change smallPairCoefficient p cy.r cy.C (3/10)/cy.PStar ≤ 4*(thetaQ : ℝ)*fixedZ B Dq ∧
    max (largePairK1 p cy.r cy.C ((2 : ℝ)^(1/p)) (3/10))
      (largePairK1 p cy.r cy.C ((2 : ℝ)^(1/p)) (7/10))/cy.PStar ≤ 4*(thetaQ : ℝ)*fixedZ B Dq
  constructor
  · apply le_trans (div_le_div_of_nonneg_right (direct_upper_small_le hp34 ht.2.le) hm.le)
    apply (div_le_iff₀ hm).mpr
    nlinarith only [hs]
  · apply (div_le_iff₀ hm).mpr
    nlinarith only [hl]

end HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
