/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectUniformCurvature
public import HlawkaSchatten.AboveExponent.Comparison.ProjectedEnergy

/-! # The original direct frozen-D allocation pays the actual cyclic projection -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

noncomputable def directFixedM (B : Fin 754 → RatBounds) (Dq : ℚ) : ℝ :=
  2*directOther B-(hi B 74)^2/(Dq : ℝ)
noncomputable def directFixedZ (B : Fin 754 → RatBounds) (Dq : ℚ) : ℝ :=
  min (1/(2*(Dq : ℝ))) (1/((3/2 : ℝ)/directTotal B+2/directFixedM B Dq))

theorem directFixedZ_positive {B : Fin 754 → RatBounds} {Dq : ℚ}
    (hD : 0 < (Dq : ℝ)) (hcw : 0 < directTotal B) (hM : 0 < directFixedM B Dq) :
    0 < directFixedZ B Dq := by
  unfold directFixedZ
  apply lt_min
  · positivity
  · exact one_div_pos.mpr (add_pos (div_pos (by norm_num) hcw) (div_pos (by norm_num) hM))

theorem original_direct_allocation {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hD0 : 1/directDiagonal (actualBounds nodes)+(hi (actualBounds nodes) 1)^2/
      (2*directOther (actualBounds nodes)) ≤ (Dq : ℝ)) (ht0 : 0 < tau) (ht1 : tau ≤ 1) :
    let B := actualBounds nodes
    0 < (Dq : ℝ) ∧ 1/directDiagonal B+tau^2/(2*directOther B) ≤ (Dq : ℝ) ∧
      (1+2*(normalizedModel p tau mu).r)^2/(Dq : ℝ)+directFixedM B Dq ≤ 2*directOther B ∧
      projectionCoefficient (Dq : ℝ) (directFixedM B Dq) (directTotal B) = directFixedZ B Dq := by
  let B := actualBounds nodes
  have hp := original_direct_common_positive thetaQ p tau mu hinputs hcheck hshape hcommon
  have hDpos : 0 < (Dq : ℝ) :=
    (add_pos_of_pos_of_nonneg (one_div_pos.mpr hp.1)
      (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) hp.2.1).le)).trans_le hD0
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have ht := contains_at hr 1 (by change 1 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 1) tau at ht
  rw [boundsAt_take nodes 754 1 (by decide)] at ht
  have hh := contains_at hr 74 (by change 74 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 74) (EndpointNormalizedModel541.v74 p tau mu) at hh
  have hh74 : EndpointNormalizedModel541.v74 p tau mu = (normalizedModel p tau mu).h := by
    simpa only [EndpointNormalizedModel541.interpretedModel] using
      congrArg RealNormalizedRoots.h (EndpointNormalizedModel541.normalized_model p tau mu)
  rw [boundsAt_take nodes 754 74 (by decide),hh74] at hh
  have ht2 : tau^2 ≤ ((boundsAt nodes 1).hi : ℝ)^2 := pow_le_pow_left₀ ht0.le ht.2 2
  have hh0 : 0 ≤ (normalizedModel p tau mu).h := by
    change 0 ≤ 1+2*((1-tau)/2)
    linarith only [ht1]
  have hh2 : ((normalizedModel p tau mu).h)^2 ≤ ((boundsAt nodes 74).hi : ℝ)^2 :=
    pow_le_pow_left₀ hh0 hh.2 2
  have htdiv := div_le_div_of_nonneg_right ht2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp.2.1.le)
  have hhdiv := div_le_div_of_nonneg_right hh2 hDpos.le
  have halloc := add_le_add (le_refl (1/directDiagonal B)) htdiv
  refine ⟨hDpos,halloc.trans hD0,?_,rfl⟩
  change (normalizedModel p tau mu).h^2/(Dq : ℝ)+
    (2*directOther B-(hi B 74)^2/(Dq : ℝ)) ≤ 2*directOther B
  change (normalizedModel p tau mu).h^2/(Dq : ℝ) ≤ (hi B 74)^2/(Dq : ℝ) at hhdiv
  linarith only [hhdiv]

end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
