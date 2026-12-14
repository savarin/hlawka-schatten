/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddlePaymentsV3
public import HlawkaSchatten.AboveExponent.Checks.EndpointLargePairBinding
public import HlawkaSchatten.AboveExponent.Comparison.SmallPairUnitPhysical

/-! # Original direct middle small-domain and Q guards have their actual meanings -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate GraphWitnessErasure
set_option maxRecDepth 65536

theorem direct_middle_small_eq {p tau : ℝ} (hp3 : 3 ≤ p) (hp34 : p ≤ (17/5 : ℝ)) :
    smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10) =
      smallValue p tau := by
  by_cases hp : p ≤ 3
  · have he : p=3 := le_antisymm hp hp3
    subst p
    norm_num [smallPairCoefficient,smallValue,largePairB]
    <;> ring_nf <;> simp
  · simp only [smallPairCoefficient,if_pos hp34,if_neg hp,one_mul,smallValue,largePairB]

theorem actual_model_789 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v789 B thetaQ Dq p tau mu = (3/10 : ℝ)/largePairB p (3/10)-(2 : ℝ)^(1/p)*(normalizedModel p tau 0).r := by
  norm_num [v789, v788, v787, v764, v763, v762, v761, v760, v759, v758, v757, v756, v786, v785, v781, v780, v779, v778, v777, v776, v775, v774, v773, v770, v769, v772, v771, v784, v783, v782, v754,EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32,ProjectedEndpointTemplate.base_46,normalizedModel,largePairB,
    div_eq_mul_inv,sub_eq_add_neg]
  <;> ring_nf <;> simp

theorem actual_model_856 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    v856 B thetaQ Dq p tau mu = (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1)-2*(normalizedModel p tau 0).r^(p-1) := by
  norm_num [v856, v855, v854, v851, v853, v852, v850, v849, v768, v767, v766, v765, v848, v754, v847, v764, v763, v762, v761, v760, v759, v758, v757, v756,EndpointNormalizedModel541.v0,
    ProjectedEndpointTemplate.base_32,ProjectedEndpointTemplate.base_46,normalizedModel,largePairB,
    div_eq_mul_inv,sub_eq_add_neg]
  <;> ring_nf <;> simp

theorem original_direct_middle_q_conditions {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hsmall : (⟨13,789⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,925⟩ : NamedGuard) ∈ guards) (hG : (⟨20,856⟩ : NamedGuard) ∈ guards) :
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
  · obtain ⟨x,hx,hpos⟩ := hn ⟨14,925⟩ hR
    change some (v925 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [model_925] at hx
    have he := Option.some.inj hx
    have hh : 0 < ProjectedEndpointTemplate.endpointR p tau (3/10) := by
      simpa [← he,guardHolds,(show guardStrict (14 : Fin 43)=true by decide)] using hpos
    simpa only [ProjectedEndpointTemplate.endpointR_eq_largePairR p tau (3/10) (by norm_num)] using hh
  · obtain ⟨x,hx,hpos⟩ := hn ⟨20,856⟩ hG
    change some (v856 (actualBounds nodes) thetaQ Dq p tau mu) = some x at hx
    rw [actual_model_856] at hx
    have he := Option.some.inj hx
    have hh : 0 ≤ (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1)-
        2*(normalizedModel p tau 0).r^(p-1) := by
      simpa [← he,guardHolds,(show guardStrict (20 : Fin 43)=false by decide)] using hpos
    exact sub_nonneg.mp hh

end HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
