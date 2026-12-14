/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectCoefficientFrame
public import HlawkaSchatten.AboveExponent.Checks.GuardLowerSoundness
public import HlawkaSchatten.AboveExponent.Comparison.ReferenceUnit

/-! # Original direct exponent and lower-coordinate domains -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

structure BaseDomains (B : Fin 754 → RatBounds) (p tau mu : ℝ) : Prop where
  e_p : lo B 0 ≤ p
  p_E : p ≤ hi B 0
  a_pos : 0 < lo B 11
  u_pos : 0 < lo B 22
  d_pos : 0 < lo B 47
  a_lower : lo B 11 ≤ (normalizedModel p tau mu).a
  u_lower : lo B 22 ≤ (normalizedModel p tau mu).u
  d_lower : lo B 47 ≤ (normalizedModel p tau mu).d
  a_upper : lo B 11 < 1
  u_upper : lo B 22 < 1
  d_upper : lo B 47 < 1

theorem original_direct_base_domains {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hp : 0 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) :
    BaseDomains (actualBounds nodes) p tau mu := by
  let B := actualBounds nodes
  have hr := direct_values_enclosed thetaQ p tau mu hinputs hcheck hshape
  have h11 := contains_at hr 11 (by change 11 < 754; decide)
  have h22 := contains_at hr 22 (by change 22 < 754; decide)
  have h47 := contains_at hr 47 (by change 47 < 754; decide)
  change Contains (boundsAt (nodes.take 754) 11) (EndpointNormalizedModel541.v11 p tau mu) at h11
  change Contains (boundsAt (nodes.take 754) 22) (EndpointNormalizedModel541.v22 p tau mu) at h22
  change Contains (boundsAt (nodes.take 754) 47) (EndpointNormalizedModel541.v47 p tau mu) at h47
  rw [boundsAt_take nodes 754 11 (by decide), ProjectedCoefficientTemplate.base_11] at h11
  rw [boundsAt_take nodes 754 22 (by decide), ProjectedCoefficientTemplate.base_22] at h22
  rw [boundsAt_take nodes 754 47 (by decide), ProjectedCoefficientTemplate.base_47] at h47
  have he := exponent_enclosed thetaQ p tau mu hinputs hcheck hshape
  have ha := checked_guard_lower hcheck ⟨27,11⟩ (hrequired _ (by simp))
  have hu := checked_guard_lower hcheck ⟨34,22⟩ (hrequired _ (by simp))
  have hd := checked_guard_lower hcheck ⟨29,47⟩ (hrequired _ (by simp))
  change 0 < lo B 11 at ha
  change 0 < lo B 22 at hu
  change 0 < lo B 47 at hd
  have hneg : -1/p < 0 := div_neg_of_neg_of_pos (by norm_num) hp
  have ha1 : (normalizedModel p tau mu).a < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3) hneg
  have hu1 : (normalizedModel p tau mu).u < 1 := by
    change (2+tau^p)^(-1/p) < 1
    have htau : 0 ≤ tau^p := Real.rpow_nonneg ht.1.le _
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith only [htau] : 1 < 2+tau^p) hneg
  have hup : 0 ≤ (normalizedModel p tau mu).u := by
    change 0 ≤ (2+tau^p)^(-1/p)
    apply Real.rpow_nonneg
    have htau : 0 ≤ tau^p := Real.rpow_nonneg ht.1.le _
    linarith only [htau]
  have hdu : (normalizedModel p tau mu).d ≤ (normalizedModel p tau mu).u := by
    change tau*(normalizedModel p tau mu).u ≤ (normalizedModel p tau mu).u
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2.le hup
  exact ⟨he.1,he.2,ha,hu,hd,h11.1,h22.1,h47.1,h11.1.trans_lt ha1,
    h22.1.trans_lt hu1,h47.1.trans_lt (hdu.trans_lt hu1)⟩

end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
