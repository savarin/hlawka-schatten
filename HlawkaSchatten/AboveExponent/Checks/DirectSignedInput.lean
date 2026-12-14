/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectUniformCurvature
public import HlawkaSchatten.AboveExponent.Comparison.Reflection

/-! # The original direct physical curvature for actual signed input rows -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

theorem original_direct_signed_input {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 2 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : mu ≤ 1)
    (U : Fin 3 → ℝ) (i : Fin 3) (hdiag : U i ≤ 0) (hother : ∀ m, m ≠ i → 0 ≤ U m)
    (hUp : powerSum p U = 1) {n : ℝ} (hn0 : (19/50 : ℝ) ≤ n) (hn1 : n ≤ 1) :
    let B := actualBounds nodes
    let cy := normalizedModel p tau mu
    let Y := projectionStar cy.u cy.d i
    ∃ f : ℝ, (∑ m, (if m=i then directDiagonal B else directOther B)*
      (n*(U m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p (n • U) (cy.nStar • Y)-
        (thetaQ : ℝ)*normSupportDefect p (cy.nStar • Y) (n • U)) := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := projectionStar cy.u cy.d i
  let V := reflectCoordinate i U
  have hV (m : Fin 3) : 0 ≤ V m := by
    by_cases hm : m=i
    · subst m
      simpa [V, reflectCoordinate] using neg_nonneg.mpr hdiag
    · simpa [V, reflectCoordinate, hm] using hother m hm
  have hVp : powerSum p V = 1 := by rw [reflectCoordinate_powerSum]; exact hUp
  have hYe : positiveReferenceUnit p tau i = reflectCoordinate i Y := by
    ext m
    by_cases hm : m=i <;>
      simp [positiveReferenceUnit, reflectCoordinate, Y, cy, projectionStar, normalizedModel, hm]
  obtain ⟨f,hf⟩ := original_direct_uniform_input thetaQ p tau mu hinputs hcheck hshape
    hbase hscalar0 hscalar1 hcommon hfloor hp ht hmu V hV hVp i hn0 hn1
  rw [hYe] at hf
  have hforward : normSupportDefect p (n • V) (cy.nStar • reflectCoordinate i Y) =
      normSupportDefect p (n • U) (cy.nStar • Y) := by
    simpa only [reflectCoordinate_smul] using reflectCoordinate_support p i (n • U) (cy.nStar • Y)
  have hreverse : normSupportDefect p (cy.nStar • reflectCoordinate i Y) (n • V) =
      normSupportDefect p (cy.nStar • Y) (n • U) := by
    simpa only [reflectCoordinate_smul] using reflectCoordinate_support p i (cy.nStar • Y) (n • U)
  rw [hforward, hreverse] at hf
  have herr (m : Fin 3) : (n*(V m-reflectCoordinate i Y m)-f*reflectCoordinate i Y m)^2 =
      (n*(U m-Y m)-f*Y m)^2 := by
    by_cases hm : m=i
    · simp only [V, reflectCoordinate, if_pos hm]
      ring
    · simp only [V, reflectCoordinate, if_neg hm]
  simp_rw [herr] at hf
  exact ⟨f, hf⟩

end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
