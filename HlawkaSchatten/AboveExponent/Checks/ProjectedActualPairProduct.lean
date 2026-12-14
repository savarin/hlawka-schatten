/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedUnitPairProduct

/-! # Original common product estimate for the actual sharp triple's complementary pair -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate Set
set_option maxRecDepth 65536

private theorem actual_pair_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < lpNorm p v) : powerSum p (fun m => v m/lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']

theorem original_actual_pair_product {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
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
    (htheta : 0 < (thetaQ : ℝ)) (X : SharpTriple p) (i : Fin 3)
    (hhead : 0 < stationarityPair X.inputs i i)
    (hTV : pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/lpNorm p (stationarityPair X.inputs i))) ≤ 17/25) :
    let cy := normalizedModel p tau 0
    let Y := cyclicReference p tau
    normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i)^2 ≤
      (4*(thetaQ : ℝ)*fixedZ (actualBounds nodes) Dq)*
      normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i)*
        ((projectionPairError X.inputs cy.r i (projectionNext i))^2+
          (projectionPairError X.inputs cy.r i (projectionPrev i))^2) := by
  let cy := normalizedModel p tau 0
  let Y := cyclicReference p tau
  let q := stationarityPair X.inputs i
  let P := lpNorm p q
  let U := fun m => q m/P
  let v := cyclicCoordinates i U
  have hp0 : 0 < p := by linarith only [hp]
  have hP : 0 < P := X.pair_pos i
  have hU : powerSum p U = 1 := actual_pair_normalized_unit hp0 q hP
  have hv : powerSum p v = 1 := (cyclicCoordinates_powerSum p i U).trans hU
  have hb : 0 < v 0 := by change 0 < q i/P; exact div_pos hhead hP
  have hact : P • v = cyclicCoordinates i q := by
    change P • cyclicCoordinates i U = cyclicCoordinates i q
    rw [← cyclicCoordinates_smul]
    congr 1
    ext m
    change P*(q m/P) = q m
    field_simp [hP.ne']
  have href : cy.PStar • largePairReference cy.r cy.C = cyclicCoordinates i (stationarityPair Y i) := by
    rw [normalized_reference_pair_rows (p := p) (by linarith only [ht.1]) ht.2 i,
      cyclicCoordinates_smul, normalized_pair_cyclic_coordinates]
  have h0 : P*v 0 = q i := congrFun hact 0
  have h1 : P*v 1 = q (projectionNext i) := congrFun hact 1
  have h2 : P*v 2 = q (projectionPrev i) := congrFun hact 2
  have he1 : P*(v 1-cy.r*v 0) = projectionPairError X.inputs cy.r i (projectionNext i) := by
    calc
      _ = P*v 1-cy.r*(P*v 0) := by ring
      _ = q (projectionNext i)-cy.r*q i := by rw [h1,h0]
      _ = _ := rfl
  have he2 : P*(v 2-cy.r*v 0) = projectionPairError X.inputs cy.r i (projectionPrev i) := by
    calc
      _ = P*v 2-cy.r*(P*v 0) := by ring
      _ = q (projectionPrev i)-cy.r*q i := by rw [h2,h0]
      _ = _ := rfl
  have hs := original_unit_pair_product thetaQ Dq p tau mu hinputs hcheck hshape hproj hpaid
    hsmall hR hG row hrow hep hrUpper hp hp3 ht htheta P hP v hv hb hTV
  change normSupportDefect p (P • v) (cy.PStar • largePairReference cy.r cy.C)^2 ≤
    (4*(thetaQ : ℝ)*fixedZ (actualBounds nodes) Dq)*
      normSupportDefect p (cy.PStar • largePairReference cy.r cy.C) (P • v)*
        ((P*(v 1-cy.r*v 0))^2+(P*(v 2-cy.r*v 0))^2) at hs
  simpa only [hact, href, cyclicCoordinates_support, he1, he2] using hs

end HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
