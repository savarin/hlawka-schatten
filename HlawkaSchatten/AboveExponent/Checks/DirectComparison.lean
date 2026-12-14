/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectInputEnergy
public import HlawkaSchatten.AboveExponent.Comparison.ActualCyclicPairProduct
public import HlawkaSchatten.AboveExponent.Comparison.PairCoupling

/-! # Actual direct support-cost comparison from the original finite scalar interfaces -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536

theorem original_direct_cost_nonnegative {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu V : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hscalar2 : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hD0 : 1/directDiagonal (actualBounds nodes)+(hi (actualBounds nodes) 1)^2/
      (2*directOther (actualBounds nodes)) ≤ (Dq : ℝ))
    (hM : 0 < directFixedM (actualBounds nodes) Dq)
    (hp : (27/10 : ℝ) ≤ p) (hpU : p ≤ (17/4 : ℝ)) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (htheta : 0 < (thetaQ : ℝ))
    (hVlow : (17/25 : ℝ) ≤ V) (hVupper : V ≤ (7/10 : ℝ))
    (hsmallDomain : (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r ≤ (3/10 : ℝ)/largePairB p (3/10))
    (hsmallPay : smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10)/
      (normalizedModel p tau 0).PStar ≤ 4*(thetaQ : ℝ)*directFixedZ (actualBounds nodes) Dq)
    (hlargePay : max (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
      ((2 : ℝ)^(1/p)) (3/10)) (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
        ((2 : ℝ)^(1/p)) V)/(normalizedModel p tau 0).PStar ≤
          4*(thetaQ : ℝ)*directFixedZ (actualBounds nodes) Dq)
    (hR : 0 < largePairR p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (3/10))
    (hd : 0 < largePairD p (normalizedModel p tau 0).r ((2 : ℝ)^(1/p)) (3/10))
    (hG : 2*(normalizedModel p tau 0).r^(p-1) ≤
      (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1))
    (hL : largePairL p (normalizedModel p tau 0).r ((2 : ℝ)^(1/p)) (3/10) ≤ 11*(p-2)/20)
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ V) :
    0 ≤ comparisonForwardCost p mu X (cyclicReference p tau)-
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
  let K := 4*(thetaQ : ℝ)*directFixedZ (actualBounds nodes) Dq
  have hp2 : 2 < p := by linarith only [hp]
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
  have hreference := cyclicReference_norms hp2 htHalf
  have hB (i : Fin 3) : 0 ≤ B i := by
    have hy : 0 < lpNorm p (stationarityPair Y i) := by
      rw [hreference.2.2.2.2.2.2 i]
      exact hreference.2.2.1
    exact normSupportDefect_nonneg hp2 _ _ hy (X.pair_pos i)
  have hZ (i : Fin 3) : 0 ≤ Z i := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpos := original_direct_common_positive thetaQ p tau mu hinputs hcheck hshape hcommon
  have ha := original_direct_allocation thetaQ Dq p tau mu hinputs hcheck hshape hcommon hD0
    (by linarith only [ht.1]) ht.2.le
  have hZ0 : 0 < directFixedZ (actualBounds nodes) Dq := directFixedZ_positive ha.1 hpos.2.2 hM
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hproduct (i : Fin 3) : (A i)^2 ≤ K*B i*Z i :=
    actual_cyclic_pair_product hp hpU ht hVlow hVupper hsmallDomain hsmallPay hlargePay
      hR hd hG hL X i (hhead i) (hTV i)
  have henergy : directFixedZ (actualBounds nodes) Dq*(∑ i, Z i) ≤ E :=
    original_direct_input_energy thetaQ Dq p tau mu hinputs hcheck hshape hbase
      hscalar0 hscalar1 hscalar2 hcommon hfloor hD0 hM hp2 htHalf hmu0 hmu1 X hN hdiag hother hW
  have hc := comparison_energy_coupling A B Z hB hZ hK htheta hproduct (le_refl K) henergy
  have he : comparisonForwardCost p mu X Y - (thetaQ : ℝ)*comparisonReverseCost p mu X Y =
      E-(∑ i, (A i-(thetaQ : ℝ)*B i)) := by
    unfold comparisonForwardCost comparisonReverseCost
    dsimp only [E, A, B]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [he]
  exact hc

end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
