/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedInputEnergy
public import HlawkaSchatten.AboveExponent.Checks.ProjectedActualPairProduct

/-! # The original checked projected comparison has a nonnegative actual support-cost difference -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536

theorem original_projected_cost_nonnegative {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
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
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 17/25) :
    0 ≤ comparisonForwardCost p mu X (cyclicReference p tau) -
      (thetaQ : ℝ)*comparisonReverseCost p mu X (cyclicReference p tau) := by
  let cy := normalizedModel p tau 0
  let Y := cyclicReference p tau
  let A := fun i => normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i)
  let B := fun i => normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i)
  let Z := fun i => (projectionPairError X.inputs cy.r i (projectionNext i))^2+
    (projectionPairError X.inputs cy.r i (projectionPrev i))^2
  let E := (2-mu)*(∑ i, (normSupportDefect p (X.inputs i) (Y i) -
    (thetaQ : ℝ)*normSupportDefect p (Y i) (X.inputs i))) +
    mu*(normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) -
      (thetaQ : ℝ)*normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs))
  let K := 4*(thetaQ : ℝ)*fixedZ (actualBounds nodes) Dq
  have hp2 : 2 < p := by linarith only [hp]
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
  have hreference := cyclicReference_norms hp2 htHalf
  have hB (i : Fin 3) : 0 ≤ B i := by
    have hy : 0 < lpNorm p (stationarityPair Y i) := by
      rw [hreference.2.2.2.2.2.2 i]
      exact hreference.2.2.1
    exact normSupportDefect_nonneg hp2 _ _ hy (X.pair_pos i)
  have hZ (i : Fin 3) : 0 ≤ Z i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hZ0 : 0 < fixedZ (actualBounds nodes) Dq := hpaid.Z_pos
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hproduct (i : Fin 3) : (A i)^2 ≤ K*B i*Z i :=
    original_actual_pair_product thetaQ Dq p tau mu hinputs hcheck hshape hproj hpaid hsmall hR hG
      row hrow hep hrUpper hp hp3 ht htheta X i (hhead i) (hTV i)
  have henergy : fixedZ (actualBounds nodes) Dq*(∑ i, Z i) ≤ E :=
    ProjectedCoefficientTemplate.original_input_energy thetaQ Dq p tau mu hinputs hcheck hproj
      hrequired0 hrequired1 hrequired2 hrequiredC hhalf0 hhalf1 hhalf2 hpaid
      hp2 hp3 htHalf hmu0 hmu1 X hN hdiag hother hW
  have hc := comparison_energy_coupling A B Z hB hZ hK htheta hproduct (le_refl K) henergy
  have he : comparisonForwardCost p mu X Y - (thetaQ : ℝ)*comparisonReverseCost p mu X Y =
      E-(∑ i, (A i-(thetaQ : ℝ)*B i)) := by
    unfold comparisonForwardCost comparisonReverseCost
    dsimp only [E, A, B]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [he]
  exact hc

end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
