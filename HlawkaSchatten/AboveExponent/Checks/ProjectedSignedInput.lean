/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedUniformCurvature
public import HlawkaSchatten.AboveExponent.Comparison.Reflection

/-! # Original physical curvature for the signed input row -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

theorem cyclic_coordinate_quadratic (cd co : ℝ) (e : Fin 3 → ℝ) (i : Fin 3) :
    (∑ m, (if m=i then cd else co)*(e m)^2) =
      cd*(e i)^2 + co*((e (projectionNext i))^2+(e (projectionPrev i))^2) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

theorem original_signed_input {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired0 : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hrequired1 : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hrequiredC : ∀ g ∈ ([⟨22,498⟩,⟨23,501⟩,⟨24,502⟩] : List NamedGuard), g ∈ guards)
    (hhalf0 : 0 ≤ v160 (actualBounds nodes) thetaQ p tau mu)
    (hhalf1 : 0 ≤ v281 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht0 : 0 < tau) (ht1 : tau ≤ 1) (hmu : mu ≤ 1)
    (U : Fin 3 → ℝ) (i : Fin 3) (hdiag : U i ≤ 0) (hother : ∀ m, m ≠ i → 0 ≤ U m)
    (hUp : powerSum p U = 1) {n : ℝ} (hn0 : (19/50 : ℝ) ≤ n) (hn1 : n ≤ 1) :
    let B := actualBounds nodes
    let cy := normalizedModel p tau mu
    let Y := projectionStar cy.u cy.d i
    ∃ f : ℝ, (∑ m, (if m=i then projectedDiagonal B else projectedOther B)*
      (n*(U m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p (n • U) (cy.nStar • Y) -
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
  obtain ⟨f, hf⟩ := original_uniform_input thetaQ p tau mu hinputs hcheck hshape
    hrequired0 hrequired1 hrequiredC hhalf0 hhalf1 hp hp3 ht0 ht1 hmu V hV hVp i hn0 hn1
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

end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
