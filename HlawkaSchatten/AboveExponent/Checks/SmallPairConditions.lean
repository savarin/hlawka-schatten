/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointConditions
public import HlawkaSchatten.AboveExponent.Checks.ProjectedRootSoundness
public import HlawkaSchatten.AboveExponent.Comparison.SmallPairUnitPhysical
public import HlawkaSchatten.AboveExponent.Comparison.ReferencePairBinding

/-! # The original small guard and common scalar payment have their actual physical meanings -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure NormalizedModelFrame Set
set_option maxRecDepth 65536

theorem model_538 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v538 B thetaQ Dq p tau mu = (3/10 : ℝ)/largePairB p (3/10) -
      (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r := by
  norm_num [v538, v537, v536, v535, v534, v533, v532, v531, v530, v529, v528, v527,
    v526, v525, v524, v523, v522, v521, v520, v519, v518, v517, v516, v515, v514,
    v513, v512, v511, v510, v509, v508, v507, v506, v505, v504, v503,
    EndpointNormalizedModel541.v0, base_32, normalizedModel, largePairB,
    div_eq_mul_inv, sub_eq_add_neg]
  <;> ring

theorem original_small_guard {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hG : (⟨13,538⟩ : NamedGuard) ∈ guards) :
    (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r ≤ (3/10 : ℝ)/largePairB p (3/10) := by
  obtain ⟨ys, heval, _hrel, hn⟩ := graphCheck_sound hinputs hcheck
  have hfull : evalGraph [p,tau,mu] nodes = some (values (actualBounds nodes) thetaQ Dq p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton (actualBounds nodes) thetaQ Dq p tau mu)
  have hy : ys = values (actualBounds nodes) thetaQ Dq p tau mu := Option.some.inj (heval.symm.trans hfull)
  subst ys
  obtain ⟨x, hx, hpos⟩ := hn ⟨13,538⟩ hG
  change some (v538 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
  rw [model_538] at hx
  have he := Option.some.inj hx
  have hh : 0 ≤ (3/10 : ℝ)/largePairB p (3/10)-(2 : ℝ)^(1/p)*(normalizedModel p tau 0).r := by
    simpa [← he, guardHolds, (show guardStrict (13 : Fin 43) = false by decide)] using hpos
  exact sub_nonneg.mp hh

theorem actual_pair_length_floor {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true)
    (hshape : ProjectedCoefficientTemplate.projectedTemplateCheck nodes thetaQ = true) :
    lo (actualBounds nodes) 68 ≤ (normalizedModel p tau 0).PStar := by
  have hr := ProjectedCoefficientTemplate.projected_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have hb := contains_at hr 68 (by change 68 < 503; decide)
  change Contains (boundsAt (nodes.take 503) 68) (EndpointNormalizedModel541.v68 p tau mu) at hb
  have he : EndpointNormalizedModel541.v68 p tau mu = (normalizedModel p tau mu).PStar := by
    simpa only [EndpointNormalizedModel541.interpretedModel] using
      congrArg RealNormalizedRoots.PStar (EndpointNormalizedModel541.normalized_model p tau mu)
  rw [ProjectedCoefficientTemplate.boundsAt_take nodes (by decide : 68 < 503), he] at hb
  exact hb.1

theorem projected_small_coefficient_eq {p tau : ℝ} (hp3 : p ≤ 3) :
    smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10) =
      smallValue p tau := by
  have hp34 : p ≤ (17/5 : ℝ) := by linarith only [hp3]
  simp only [smallPairCoefficient, smallValue, if_pos hp34, if_pos hp3, one_mul, largePairB]

theorem actual_scalar_payments {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true)
    (hshape : ProjectedCoefficientTemplate.projectedTemplateCheck nodes thetaQ = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht : tau ∈ Ioo (1/2 : ℝ) 1) (htheta : 0 < (thetaQ : ℝ)) :
    let B := actualBounds nodes
    let cy := normalizedModel p tau 0
    smallPairCoefficient p cy.r cy.C (3/10)/cy.PStar ≤ 4*(thetaQ : ℝ)*fixedZ B Dq ∧
      max (largePairK1 p cy.r cy.C ((2 : ℝ)^(1/p)) (3/10))
        (largePairK1 p cy.r cy.C ((2 : ℝ)^(1/p)) (17/25))/cy.PStar ≤ 4*(thetaQ : ℝ)*fixedZ B Dq := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau 0
  have hM : 0 < cy.PStar := by
    rw [normalized_reference_pair_length hp ht]
    exact (cyclicReference_norms hp ht).2.2.1
  have hf := actual_pair_length_floor thetaQ p tau mu hinputs hcheck hshape
  have hZ : 0 < fixedZ B Dq := hpaid.Z_pos
  have hmul := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 4*(thetaQ : ℝ)*fixedZ B Dq)
  change 4*(thetaQ : ℝ)*fixedZ B Dq*lo B 68 ≤
    4*(thetaQ : ℝ)*fixedZ B Dq*cy.PStar at hmul
  have hgoal : fixedGoal B thetaQ Dq ≤ 4*(thetaQ : ℝ)*cy.PStar*fixedZ B Dq := by
    dsimp only [fixedGoal]
    nlinarith only [hmul]
  have hs := hpaid.small_strict.le.trans hgoal
  have hl := (actual_endpoint_max_paid hpaid ht.2.le).le.trans hgoal
  constructor
  · rw [projected_small_coefficient_eq hp3]
    apply (div_le_iff₀ hM).mpr
    nlinarith only [hs]
  · apply (div_le_iff₀ hM).mpr
    nlinarith only [hl]

end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
