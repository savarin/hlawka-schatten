/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectSignedInput
public import HlawkaSchatten.AboveExponent.Checks.DirectAllocation
public import HlawkaSchatten.AboveExponent.Checks.ProjectedSignedInput
public import HlawkaSchatten.AboveExponent.Comparison.ReferenceBinding

/-! # Original direct coefficients pay the actual sharp-triple input and total energy -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

private theorem direct_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < lpNorm p v) : powerSum p (fun m => v m/lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']

theorem original_direct_input_energy {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ Dq : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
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
    (hp : 2 < p) (ht : tau ∈ Ioo (1/2 : ℝ) 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (X : SharpTriple p) (hN : ∀ i, (19/50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m) :
    let B := actualBounds nodes
    let cy := normalizedModel p tau mu
    let Y := cyclicReference p tau
    directFixedZ B Dq*(∑ i, ((projectionPairError X.inputs cy.r i (projectionNext i))^2+
      (projectionPairError X.inputs cy.r i (projectionPrev i))^2)) ≤
      (2-mu)*(∑ i, (normSupportDefect p (X.inputs i) (Y i)-
        (thetaQ : ℝ)*normSupportDefect p (Y i) (X.inputs i)))+
      mu*(normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y)-
        (thetaQ : ℝ)*normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs)) := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := cyclicReference p tau
  let n := fun i => lpNorm p (X.inputs i)
  let inputEnergy := fun i => (2-mu)*(normSupportDefect p (X.inputs i) (Y i) -
    (thetaQ : ℝ)*normSupportDefect p (Y i) (X.inputs i))
  let totalEnergy := mu*(normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) -
    (thetaQ : ℝ)*normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs))
  have hp0 : 0 < p := by linarith only [hp]
  have ht0 : 0 < tau := by linarith only [ht.1]
  have ht01 : tau ∈ Ioo (0 : ℝ) 1 := ⟨ht0,ht.2⟩
  have ht2 : tau < 2 := by linarith only [ht.2]
  have hrow (i : Fin 3) : ∃ f : ℝ,
      let e := fun m => projectionInputError X.inputs n cy.u cy.d i m - f*projectionStar cy.u cy.d i m
      directDiagonal B*(e i)^2 + directOther B*((e (projectionNext i))^2+(e (projectionPrev i))^2) ≤
        inputEnergy i := by
    let U := fun m => X.inputs i m/n i
    have hUp : powerSum p U = 1 := direct_normalized_unit hp0 _ (X.input_pos i)
    have hUd : U i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hdiag i) (X.input_pos i).le
    have hUo (m : Fin 3) (hm : m ≠ i) : 0 ≤ U m :=
      div_nonneg (hother i m hm) (X.input_pos i).le
    obtain ⟨f,hf⟩ := original_direct_signed_input thetaQ p tau mu hinputs hcheck hshape
      hbase hscalar0 hscalar1 hcommon hfloor hp ht01 hmu1 U i hUd hUo hUp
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
    change (∑ m, (if m=i then directDiagonal B else directOther B)*
      (n i*(U m-projectionStar cy.u cy.d i m)-f*projectionStar cy.u cy.d i m)^2) ≤ inputEnergy i at hf
    simp_rw [herr] at hf
    rw [ProjectedCoefficientTemplate.cyclic_coordinate_quadratic] at hf
    exact ⟨f, hf⟩
  have hWp : powerSum p (stationarityTotal X.inputs) = 1 := by
    have hh := lpNorm_rpow hp0 (stationarityTotal X.inputs)
    rw [X.total_one, Real.one_rpow] at hh
    simpa only [powerSum, Real.norm_eq_abs] using hh.symm
  have htotal := original_direct_uniform_total thetaQ p tau mu hinputs hcheck hshape
    hbase hscalar2 hfloor hp0 ht01 hmu0 (stationarityTotal X.inputs) hW hWp
  have href := normalized_reference_total (mu := mu) hp ht
  rw [← href] at htotal
  have htotal' : ∃ gamma : ℝ,
      directTotal B*(∑ m, (projectionTotalError X.inputs cy.a m-gamma)^2) ≤ totalEnergy := htotal
  have ha := original_direct_allocation thetaQ Dq p tau mu hinputs hcheck hshape hcommon hD0 ht0 ht.2.le
  have hpos := original_direct_common_positive thetaQ p tau mu hinputs hcheck hshape hcommon
  have htau : tau+2*cy.r = 1 := by change tau+2*((1-tau)/2)=1; ring
  have he := projected_physical_energy X.inputs n inputEnergy (a := cy.a) rfl htau
    hpos.1 hpos.2.1 ha.1 hM hpos.2.2 ha.2.1 ha.2.2.1 hrow htotal'
  change projectionCoefficient (Dq : ℝ) (directFixedM B Dq) (directTotal B)*
    (∑ i, ((projectionPairError X.inputs cy.r i (projectionNext i))^2 +
      (projectionPairError X.inputs cy.r i (projectionPrev i))^2)) ≤ (∑ i, inputEnergy i)+totalEnergy at he
  rw [ha.2.2.2] at he
  simpa only [inputEnergy, totalEnergy, ← Finset.mul_sum] using he

end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
