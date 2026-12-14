/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.SmallPairConditions
public import HlawkaSchatten.AboveExponent.Checks.EndpointGuardSoundness
public import HlawkaSchatten.AboveExponent.Comparison.LargePairUnitPhysical
public import HlawkaSchatten.AboveExponent.Comparison.SupportNonnegative

/-! # One original checked scalar pays every actual signed unit complementary pair -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate Set
set_option maxRecDepth 65536

theorem original_unit_pair_product {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true)
    (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hproj : ProjectedCoefficientTemplate.projectedTemplateCheck nodes thetaQ = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hsmall : (⟨13,538⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,675⟩ : NamedGuard) ∈ guards) (hG : (⟨20,606⟩ : NamedGuard) ∈ guards)
    (row : ℕ × ℚ × ℚ) (hrow : row ∈ EndpointFinal.guardRows)
    (hep : (row.2.1 : ℝ) ≤ p) (hrUpper : (normalizedModel p tau 0).r ≤ (row.2.2 : ℝ))
    (hp : (27/10 : ℝ) ≤ p) (hp3 : p ≤ 3) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (htheta : 0 < (thetaQ : ℝ)) (n : ℝ) (hn : 0 < n)
    (v : Fin 3 → ℝ) (hv : powerSum p v = 1) (hb : 0 < v 0) (hTV : pairOffNorm p v ≤ 17/25) :
    let B := actualBounds nodes
    let cy := normalizedModel p tau 0
    normSupportDefect p (n • v) (cy.PStar • largePairReference cy.r cy.C)^2 ≤
      (4*(thetaQ : ℝ)*fixedZ B Dq)*
      normSupportDefect p (cy.PStar • largePairReference cy.r cy.C) (n • v)*
        ((n*(v 1-cy.r*v 0))^2+(n*(v 2-cy.r*v 0))^2) := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau 0
  have hp2 : 2 < p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hpU : p ≤ (17/4 : ℝ) := by linarith only [hp3]
  have ht0 : 0 < tau := by linarith only [ht.1]
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
  have hr : 0 < cy.r := by change 0 < (1-tau)/2; linarith only [ht.2]
  have hrU : cy.r < (3/20 : ℝ) := by change (1-tau)/2 < 3/20; linarith only [ht.1]
  have hC : 0 < cy.C := by
    change 0 < (1+2*cy.r^p)^(-1/p)
    exact Real.rpow_pos_of_pos (by positivity) _
  have hm : 0 < cy.PStar := by
    rw [normalized_reference_pair_length hp2 htHalf]
    exact (cyclicReference_norms hp2 htHalf).2.2.1
  have hpay := actual_scalar_payments thetaQ Dq p tau mu hinputs hcheck hproj hpaid hp2 hp3 htHalf htheta
  have hvnorm : lpNorm p v = 1 := by change powerSum p v^(1/p)=1; rw [hv, Real.one_rpow]
  have hrnorm := largePairReference_norm hp0 hr.le (show cy.C = (1+2*cy.r^p)^(-1/p) by rfl)
  have hnV : 0 < lpNorm p (n • v) := by rw [lpNorm_smul hp0, hvnorm, abs_of_pos hn, mul_one]; exact hn
  have hmY : 0 < lpNorm p (cy.PStar • largePairReference cy.r cy.C) := by
    rw [lpNorm_smul hp0, hrnorm, abs_of_pos hm, mul_one]
    exact hm
  have hreverse := normSupportDefect_nonneg hp2 (cy.PStar • largePairReference cy.r cy.C) (n • v) hmY hnV
  have hZ : 0 ≤ (n*(v 1-cy.r*v 0))^2+(n*(v 2-cy.r*v 0))^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hT : pairOffNorm p v ≤ (3/10 : ℝ)
  · have hg := original_small_guard thetaQ Dq p tau mu hinputs hcheck hshape hsmall
    have hs := normSupportDefect_unit_small_pair_sq_le hp2 hpU
      (by norm_num : (0 : ℝ) < 3/10) (by norm_num : (3/10 : ℝ) < 1) hr.le hC hn hm v hv hb hT hg
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay.1 hreverse) hZ)
  · have hTQ : (3/10 : ℝ) ≤ pairOffNorm p v := (lt_of_not_ge hT).le
    have hq := original_q_conditions thetaQ Dq p tau mu hinputs hcheck hshape hR hG
    have hguard := EndpointFinal.all_endpoint_guards_sound row hrow hep hr.le hrUpper
    have hs := normSupportDefect_unit_large_pair_sq_le hp hpU hr hrU
      (show cy.C = (1+2*cy.r^p)^(-1/p) by rfl) (le_refl (17/25 : ℝ))
      (by norm_num : (17/25 : ℝ) ≤ 7/10) hq.1 hguard.1 hq.2 hguard.2.le v hv hb hTQ hTV hn hm
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay.2 hreverse) hZ)

end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
