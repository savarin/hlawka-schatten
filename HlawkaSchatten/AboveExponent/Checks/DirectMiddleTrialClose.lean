/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectMiddleScalarPayments
public import HlawkaSchatten.AboveExponent.Checks.DirectTrialClose
public import HlawkaSchatten.AboveExponent.Checks.EndpointGuardSoundness

/-! # Every original middle finite scalar pays the actual local-trial comparison -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536

theorem original_middle_trial_close {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hfull : endpointTemplateCheck nodes thetaQ Dq = true)
    (hdirect : DirectCoefficientTemplate.directTemplateCheck nodes thetaQ = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hscalar2 : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ DirectCoefficientTemplate.lo (DirectCoefficientTemplate.actualBounds nodes) 0)
    (hbracket : (⟨40,120⟩ : NamedGuard) ∈ guards) (hsmall : (⟨13,789⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,925⟩ : NamedGuard) ∈ guards) (hG : (⟨20,856⟩ : NamedGuard) ∈ guards)
    (row : ℕ × ℚ × ℚ) (hrow : row ∈ EndpointFinal.guardRows)
    (hep : (row.2.1 : ℝ) ≤ p) (hrUpper : (normalizedModel p tau 0).r ≤ (row.2.2 : ℝ))
    (hp3 : 3 ≤ p) (hp34 : p ≤ (17/5 : ℝ)) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (htheta : 0 < (thetaQ : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    (hpC : criticalExponent < p) (hcost : cyclicCostPerInput p mu tau = 0)
    (hslope : cyclicCostSlope p mu tau = 0) : mu ≤ sharpReciprocal p := by
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1],ht.2⟩
  have hr : 0 ≤ (normalizedModel p tau 0).r := by change 0 ≤ (1-tau)/2; linarith only [ht.2]
  have ha := middle_paid_allocation hpaid
  have hpay := original_middle_scalar_payments thetaQ Dq p tau mu hinputs hcheck hfull hpaid
    hp3 hp34 htHalf htheta
  have hq := original_direct_middle_q_conditions thetaQ Dq p tau mu hinputs hcheck hfull hsmall hR hG
  have hg := EndpointFinal.all_endpoint_guards_sound row hrow hep hr hrUpper
  exact DirectCoefficientTemplate.original_direct_trial_close thetaQ Dq p tau mu (17/25)
    hinputs hcheck hdirect hbase hscalar0 hscalar1 hscalar2 hcommon hfloor ha.1 ha.2.1
    (by linarith only [hp3]) (by linarith only [hp34]) ht hmu0 hmu1 htheta
    (le_refl _) (by norm_num) hq.1 hpay.1 hpay.2 hq.2.1 hg.1 hq.2.2 hg.2.le
    X hN hdiag hother hW hhead hTV hpC hbracket hcost hslope

end HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
