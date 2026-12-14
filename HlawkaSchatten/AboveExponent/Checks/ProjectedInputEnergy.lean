/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedSignedInput
public import HlawkaSchatten.AboveExponent.Checks.OriginalAllocation
public import HlawkaSchatten.AboveExponent.Comparison.ReferenceBinding
public import HlawkaSchatten.AboveExponent.Comparison.ProjectedEnergy

/-! # The original checked projected coefficients pay actual sharp-triple input and total energy -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

private theorem actual_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < lpNorm p v) : powerSum p (fun m => v m/lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']

theorem original_input_energy {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired0 : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hrequired1 : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hrequired2 : ∀ g ∈ ([⟨0,403⟩,⟨4,380⟩,⟨2,459⟩,⟨6,384⟩] : List NamedGuard), g ∈ guards)
    (hrequiredC : ∀ g ∈ ([⟨22,498⟩,⟨23,501⟩,⟨24,502⟩] : List NamedGuard), g ∈ guards)
    (hhalf0 : 0 ≤ v160 (actualBounds nodes) thetaQ p tau mu)
    (hhalf1 : 0 ≤ v281 (actualBounds nodes) thetaQ p tau mu)
    (hhalf2 : 0 ≤ v406 (actualBounds nodes) thetaQ p tau mu)
    (hpaid : ProjectedEndpointTemplate.Payments (ProjectedEndpointTemplate.actualBounds nodes) thetaQ Dq p tau)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht : tau ∈ Ioo (1/2 : ℝ) 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) :
    let cy := normalizedModel p tau mu
    let Y := cyclicReference p tau
    ProjectedEndpointTemplate.fixedZ (ProjectedEndpointTemplate.actualBounds nodes) Dq *
      (∑ i, ((projectionPairError X.inputs cy.r i (projectionNext i))^2 +
        (projectionPairError X.inputs cy.r i (projectionPrev i))^2)) ≤
      (2-mu)*(∑ i, (normSupportDefect p (X.inputs i) (Y i) -
        (thetaQ : ℝ)*normSupportDefect p (Y i) (X.inputs i))) +
      mu*(normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) -
        (thetaQ : ℝ)*normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs)) := by
  let B := actualBounds nodes
  let F := ProjectedEndpointTemplate.actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := cyclicReference p tau
  let n := fun i => lpNorm p (X.inputs i)
  let inputEnergy := fun i => (2-mu)*(normSupportDefect p (X.inputs i) (Y i) -
    (thetaQ : ℝ)*normSupportDefect p (Y i) (X.inputs i))
  let totalEnergy := mu*(normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) -
    (thetaQ : ℝ)*normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs))
  have hp0 : 0 < p := by linarith only [hp]
  have ht0 : 0 < tau := by linarith only [ht.1]
  have ht2 : tau < 2 := by linarith only [ht.2]
  have hrow (i : Fin 3) : ∃ f : ℝ,
      let e := fun m => projectionInputError X.inputs n cy.u cy.d i m - f*projectionStar cy.u cy.d i m
      projectedDiagonal B*(e i)^2 + projectedOther B*((e (projectionNext i))^2+(e (projectionPrev i))^2) ≤
        inputEnergy i := by
    let U := fun m => X.inputs i m/n i
    have hUp : powerSum p U = 1 := actual_normalized_unit hp0 _ (X.input_pos i)
    have hUd : U i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hdiag i) (X.input_pos i).le
    have hUo (m : Fin 3) (hm : m ≠ i) : 0 ≤ U m :=
      div_nonneg (hother i m hm) (X.input_pos i).le
    obtain ⟨f, hf⟩ := original_signed_input thetaQ p tau mu hinputs hcheck hshape
      hrequired0 hrequired1 hrequiredC hhalf0 hhalf1 hp hp3 ht0 ht.2.le hmu1 U i hUd hUo hUp
      (hN i) (X.input_le_one i)
    have hrepr : n i • U = X.inputs i := by
      ext m
      change n i*(X.inputs i m/n i) = X.inputs i m
      have hn : n i ≠ 0 := (X.input_pos i).ne'
      field_simp [hn]
    rw [hrepr, normalized_reference_rows (p := p) (mu := mu) ht0 ht2 i] at hf
    have herr (m : Fin 3) : n i*(U m-projectionStar cy.u cy.d i m)-f*projectionStar cy.u cy.d i m =
        projectionInputError X.inputs n cy.u cy.d i m-f*projectionStar cy.u cy.d i m := by
      have hx := congrFun hrepr m
      change n i*U m = X.inputs i m at hx
      dsimp only [projectionInputError]
      nlinarith only [hx]
    change (∑ m, (if m=i then projectedDiagonal B else projectedOther B)*
      (n i*(U m-projectionStar cy.u cy.d i m)-f*projectionStar cy.u cy.d i m)^2) ≤ inputEnergy i at hf
    simp_rw [herr] at hf
    rw [cyclic_coordinate_quadratic] at hf
    exact ⟨f, hf⟩
  have hWp : powerSum p (stationarityTotal X.inputs) = 1 := by
    have hh := lpNorm_rpow hp0 (stationarityTotal X.inputs)
    rw [X.total_one, Real.one_rpow] at hh
    simpa only [powerSum, Real.norm_eq_abs] using hh.symm
  have htotal := original_uniform_total thetaQ p tau mu hinputs hcheck hshape hrequired2 hhalf2
    hp hp3 hmu0 (stationarityTotal X.inputs) hW hWp
  have href := normalized_reference_total (mu := mu) hp ht
  rw [← href] at htotal
  have htotal' : ∃ gamma : ℝ,
      projectedTotal B*(∑ m, (projectionTotalError X.inputs cy.a m-gamma)^2) ≤ totalEnergy := htotal
  have ha := original_allocation thetaQ Dq p tau mu hinputs hcheck hshape hpaid ht0 ht.2.le
  have htau : tau+2*cy.r = 1 := by change tau+2*((1-tau)/2)=1; ring
  have he := projected_physical_energy X.inputs n inputEnergy (a := cy.a) rfl htau
    hpaid.cd_pos hpaid.co_pos hpaid.D_pos hpaid.M_pos hpaid.cw_pos ha.1 ha.2.1 hrow htotal'
  change projectionCoefficient (Dq : ℝ) (ProjectedEndpointTemplate.fixedM F Dq) (projectedTotal B)*
    (∑ i, ((projectionPairError X.inputs cy.r i (projectionNext i))^2 +
      (projectionPairError X.inputs cy.r i (projectionPrev i))^2)) ≤ (∑ i, inputEnergy i)+totalEnergy at he
  rw [ha.2.2] at he
  simpa only [inputEnergy, totalEnergy, ← Finset.mul_sum] using he

end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
