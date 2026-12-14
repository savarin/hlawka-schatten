/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedComparison
public import HlawkaSchatten.AboveExponent.Checks.ProjectedClosingBracket

/-! # The original projected checks close the actual sharp reciprocal using a local cyclic trial -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536

theorem original_projected_trial_close {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : endpointTemplateCheck nodes thetaQ Dq = true)
    (hproj : ProjectedCoefficientTemplate.projectedTemplateCheck nodes thetaQ = true)
    (hpaid : Payments (actualBounds nodes) thetaQ Dq p tau)
    (hrequired0 : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hrequired1 : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hrequired2 : ∀ g ∈ ([⟨0,403⟩,⟨4,380⟩,⟨2,459⟩,⟨6,384⟩] : List NamedGuard), g ∈ guards)
    (hrequiredC : ∀ g ∈ ([⟨22,498⟩,⟨23,501⟩,⟨24,502⟩] : List NamedGuard), g ∈ guards)
    (hhalf0 : 0 ≤ ProjectedCoefficientTemplate.v160 (ProjectedCoefficientTemplate.actualBounds nodes) thetaQ p tau mu)
    (hhalf1 : 0 ≤ ProjectedCoefficientTemplate.v281 (ProjectedCoefficientTemplate.actualBounds nodes) thetaQ p tau mu)
    (hhalf2 : 0 ≤ ProjectedCoefficientTemplate.v406 (ProjectedCoefficientTemplate.actualBounds nodes) thetaQ p tau mu)
    (hsmall : (⟨13,538⟩ : NamedGuard) ∈ guards)
    (hR : (⟨14,675⟩ : NamedGuard) ∈ guards) (hG : (⟨20,606⟩ : NamedGuard) ∈ guards)
    (row : ℕ × ℚ × ℚ) (hrow : row ∈ EndpointFinal.guardRows)
    (hep : (row.2.1 : ℝ) ≤ p) (hrUpper : (normalizedModel p tau 0).r ≤ (row.2.2 : ℝ))
    (hp : (27/10 : ℝ) ≤ p) (hp3 : p ≤ 3) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (htheta : 0 < (thetaQ : ℝ))
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 17/25)
    (hpC : criticalExponent < p) (hbracket : (⟨40,120⟩ : NamedGuard) ∈ guards)
    (hcost : cyclicCostPerInput p mu tau = 0) (hslope : cyclicCostSlope p mu tau = 0) :
    mu ≤ sharpReciprocal p := by
  have hp2 : 2 < p := by linarith only [hp]
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
  exact sharpTriple_comparison_close hpC X mu (thetaQ : ℝ) (cyclicReference p tau)
    (cyclicReference_stationarity hp2 mu htHalf hcost hslope)
    (cyclicReference_cost_eq hp2 mu htHalf hcost)
    (ProjectedCoefficientTemplate.original_closing_bracket thetaQ p tau mu hinputs hcheck hproj
      hbracket hp2 htHalf htheta.le X hN hdiag hother)
    (original_projected_cost_nonnegative thetaQ Dq p tau mu hinputs hcheck hshape hproj hpaid
      hrequired0 hrequired1 hrequired2 hrequiredC hhalf0 hhalf1 hhalf2 hsmall hR hG
      row hrow hep hrUpper hp hp3 ht hmu0 hmu1 htheta X hN hdiag hother hW hhead hTV)

end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
