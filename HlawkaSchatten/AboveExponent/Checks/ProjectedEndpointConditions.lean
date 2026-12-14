/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointPaymentsV2
public import HlawkaSchatten.AboveExponent.Checks.EndpointLargePairBinding

/-! # Actual Q conditions and endpoint payments from the original checked graph -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure

/-- The original reverse-response Q guard has its actual mathematical formula. -/
theorem model_606 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v606 B thetaQ Dq p tau mu =
      (2 : ℝ) ^ (1 / p) * (normalizedModel p tau 0).C * (3 / 10 : ℝ) ^ (p - 1) -
        2 * (normalizedModel p tau 0).r ^ (p - 1) := by
  norm_num [v606, v605, v604, v603, v602, v601, v600, v599, v598, v597,
    v517, v516, v515, v514, v513, v512, v511, v510, v509, v508, v507, v506, v505, v503,
    EndpointNormalizedModel541.v0, base_32, base_46, normalizedModel,
    div_eq_mul_inv, sub_eq_add_neg]
  <;> ring

set_option maxRecDepth 65536 in
/-- Original guard occurrences pay actual R(Q)>0 and its reverse-response Q guard. -/
theorem original_q_conditions {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hR : (⟨14,675⟩ : NamedGuard) ∈ guards) (hG : (⟨20,606⟩ : NamedGuard) ∈ guards) :
    0 < largePairR p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ) ^ (1 / p)) (3 / 10) ∧
      2 * (normalizedModel p tau 0).r ^ (p - 1) ≤
        (2 : ℝ) ^ (1 / p) * (normalizedModel p tau 0).C * (3 / 10 : ℝ) ^ (p - 1) := by
  obtain ⟨ys,heval,hrel,hn⟩ := graphCheck_sound hinputs hcheck
  have hfull : evalGraph [p,tau,mu] nodes = some (values (actualBounds nodes) thetaQ Dq p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton (actualBounds nodes) thetaQ Dq p tau mu)
  have hy : ys = values (actualBounds nodes) thetaQ Dq p tau mu := Option.some.inj (heval.symm.trans hfull)
  subst ys
  constructor
  · obtain ⟨x,hx,hpos⟩ := hn ⟨14,675⟩ hR
    change some (v675 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [model_675] at hx
    have he : endpointR p tau (3 / 10) = x := Option.some.inj hx
    have hh : 0 < endpointR p tau (3 / 10) := by
      simpa [← he, guardHolds, (show guardStrict (14 : Fin 43) = true by decide)] using hpos
    simpa only [endpointR_eq_largePairR p tau (3 / 10) (by norm_num)] using hh
  · obtain ⟨x,hx,hpos⟩ := hn ⟨20,606⟩ hG
    change some (v606 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [model_606] at hx
    have he : (2 : ℝ) ^ (1 / p) * (normalizedModel p tau 0).C * (3 / 10 : ℝ) ^ (p - 1) -
        2 * (normalizedModel p tau 0).r ^ (p - 1) = x := Option.some.inj hx
    have hh : 0 ≤ (2 : ℝ) ^ (1 / p) * (normalizedModel p tau 0).C * (3 / 10 : ℝ) ^ (p - 1) -
        2 * (normalizedModel p tau 0).r ^ (p - 1) := by
      simpa [← he, guardHolds, (show guardStrict (20 : Fin 43) = false by decide)] using hpos
    exact sub_nonneg.mp hh

/-- The original checked large-pair payment is the actual maximum of the two mathematical endpoint functions. -/
theorem actual_endpoint_max_paid {B : Fin 830 → RatBounds} {thetaQ Dq : ℚ} {p tau : ℝ}
    (hpaid : Payments B thetaQ Dq p tau) (htau : tau ≤ 1) :
    max (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
      ((2 : ℝ) ^ (1 / p)) (3 / 10))
      (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
        ((2 : ℝ) ^ (1 / p)) (17 / 25)) < fixedGoal B thetaQ Dq := by
  have hh := hpaid.large_strict
  rw [endpointValue_eq_largePairK1 p tau (3 / 10) htau (by norm_num),
    endpointValue_eq_largePairK1 p tau (17 / 25) htau (by norm_num)] at hh
  exact hh

end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
