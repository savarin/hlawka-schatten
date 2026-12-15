/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperPaymentsV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointLargePairBinding
public import HlawkaSchatten.AboveExponent.Comparison.SmallPairUnitPhysical

/-! # Original direct upper small-domain and Q guards have their actual meanings -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure
set_option maxRecDepth 65536

theorem direct_upper_small_le {p tau : ℝ} (hp34 : (17/5 : ℝ) ≤ p) (ht1 : tau ≤ 1) :
    smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10) ≤
      smallValue p tau := by
  let cy := normalizedModel p tau 0
  let b0 := largePairB p (3/10)
  let U := max ((7/4 : ℝ)*(p-1)^2*cy.r^(p-2)/p)
    ((p-1)/6*(2*cy.r^(p-2)+((3/10 : ℝ)/b0)^(p-2)))
  have hp0 : 0 < p := by linarith only [hp34]
  have hp3 : ¬p ≤ 3 := by linarith only [hp34]
  have hr0 : 0 ≤ cy.r := by change 0 ≤ (1-tau)/2; linarith only [ht1]
  have hrp : 0 ≤ cy.r^p := Real.rpow_nonneg hr0 _
  have hC : 0 < cy.C := by
    change 0 < (1+2*cy.r^p)^(-1/p)
    exact Real.rpow_pos_of_pos (by linarith only [hrp]) _
  have hb : 0 < b0 := largePairB_pos hp0 (by norm_num) (by norm_num)
  have hd : 0 < cy.C*b0^(2*p-1) := mul_pos hC (Real.rpow_pos_of_pos hb _)
  have hpow : 0 ≤ cy.r^(p-2) := Real.rpow_nonneg hr0 _
  have hfirst : 0 ≤ (7/4 : ℝ)*(p-1)^2*cy.r^(p-2)/p := by positivity
  have hU : 0 ≤ U := hfirst.trans (le_max_left _ _)
  have hfactor : (if p ≤ 17/5 then (1 : ℝ) else 17/14) ≤ 17/14 := by
    split_ifs <;> norm_num
  unfold smallPairCoefficient
  dsimp only
  rw [if_neg hp3]
  change ((if p ≤ 17/5 then (1 : ℝ) else 17/14)*U)/(cy.C*b0^(2*p-1)) ≤
    U/(cy.C*b0^(2*p-1))*(17/14)
  calc
    _ ≤ ((17/14 : ℝ)*U)/(cy.C*b0^(2*p-1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hU) hd.le
    _ = _ := by ring

theorem actual_model_789 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v789 B thetaQ Dq p tau mu = (3/10 : ℝ)/largePairB p (3/10)-(2 : ℝ)^(1/p)*(normalizedModel p tau 0).r := by
  norm_num [v789, v788, v787, v764, v763, v762, v761, v760, v759, v758, v757, v756, v786, v785, v781, v780, v779, v778, v777, v776, v775, v774, v773, v770, v769, v772, v771, v784, v783, v782, v754,EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32,ProjectedEndpointTemplate.base_46,normalizedModel,largePairB,
    div_eq_mul_inv,sub_eq_add_neg]
  <;> ring_nf <;> simp

theorem actual_model_859 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v859 B thetaQ Dq p tau mu = (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1)-2*(normalizedModel p tau 0).r^(p-1) := by
  norm_num [v859, v858, v857, v854, v856, v855, v853, v852, v768, v767, v766, v765, v851, v754, v850, v764, v763, v762, v761, v760, v759, v758, v757, v756,EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32,ProjectedEndpointTemplate.base_46,normalizedModel,largePairB,
    div_eq_mul_inv,sub_eq_add_neg]
  <;> ring_nf <;> simp

theorem original_direct_upper_q_conditions {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hsmall : (⟨13,789⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,928⟩ : NamedGuard) ∈ guards) (hG : (⟨20,859⟩ : NamedGuard) ∈ guards) :
    (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r ≤ (3/10 : ℝ)/largePairB p (3/10) ∧
      0 < largePairR p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (3/10) ∧
      2*(normalizedModel p tau 0).r^(p-1) ≤
        (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1) := by
  obtain ⟨ys,heval,_hrel,hn⟩ := graphCheck_sound hinputs hcheck
  have hfull : evalGraph [p,tau,mu] nodes = some (values (actualBounds nodes) thetaQ Dq p tau mu) :=
    (templateCheck_sound hshape [p,tau,mu]).trans (eval_skeleton (actualBounds nodes) thetaQ Dq p tau mu)
  have hy : ys=values (actualBounds nodes) thetaQ Dq p tau mu := Option.some.inj (heval.symm.trans hfull)
  subst ys
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,hx,hpos⟩ := hn ⟨13,789⟩ hsmall
    change some (v789 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [actual_model_789] at hx
    have he := Option.some.inj hx
    have hh : 0 ≤ (3/10 : ℝ)/largePairB p (3/10)-(2 : ℝ)^(1/p)*(normalizedModel p tau 0).r := by
      simpa [← he,guardHolds,(show guardStrict (13 : Fin 43)=false by decide)] using hpos
    exact sub_nonneg.mp hh
  · obtain ⟨x,hx,hpos⟩ := hn ⟨14,928⟩ hR
    change some (v928 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [model_928] at hx
    have he := Option.some.inj hx
    have hh : 0 < ProjectedEndpointTemplate.endpointR p tau (3/10) := by
      simpa [← he,guardHolds,(show guardStrict (14 : Fin 43)=true by decide)] using hpos
    simpa only [ProjectedEndpointTemplate.endpointR_eq_largePairR p tau (3/10) (by norm_num)] using hh
  · obtain ⟨x,hx,hpos⟩ := hn ⟨20,859⟩ hG
    change some (v859 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [actual_model_859] at hx
    have he := Option.some.inj hx
    have hh : 0 ≤ (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1)-
        2*(normalizedModel p tau 0).r^(p-1) := by
      simpa [← he,guardHolds,(show guardStrict (20 : Fin 43)=false by decide)] using hpos
    exact sub_nonneg.mp hh

end HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
