/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.ProjectedLowerScalars
public import HlawkaSchatten.AboveExponent.Comparison.ReferenceUnit
/-! # Actual physical input endpoints and total curvature from the original checked graph -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

private theorem reference_input_length_pos {p tau mu : ℝ} (ht0 : 0 < tau) (ht1 : tau ≤ 1) :
    0 < (normalizedModel p tau mu).nStar := by
  change 0 < (3 : ℝ)^(-1/p) / ((2-tau)*(2+tau^p)^(-1/p))
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (mul_pos (by linarith only [ht1]) (Real.rpow_pos_of_pos (by positivity) _))

theorem original_physical_input0 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v160 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht0 : 0 < tau) (ht1 : tau ≤ 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : powerSum p X = 1) (i : Fin 3) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, ((2-mu)*selected0 B/(19/50 : ℝ)) *
      (∑ m, (Y m)^(p-2)*((19/50 : ℝ)*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p ((19/50 : ℝ) • X) ((normalizedModel p tau mu).nStar • Y) -
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) ((19/50 : ℝ) • X)) := by
  let B := actualBounds nodes
  let Y := positiveReferenceUnit p tau i
  have hY := positiveReferenceUnit_data (by linarith only [hp] : 0 < p) ht0 ht1 i
  have hmstar := reference_input_length_pos (p := p) (mu := mu) ht0 ht1
  have hA : 0 ≤ 2-mu := by linarith only [hmu]
  have hs := original_upper_scalars thetaQ p tau mu hinputs hcheck hshape hrequired hhalf
  have hr := original_root0 thetaQ p tau mu hinputs hcheck hshape
  have hratio : ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar/(19/50))*(19/50) =
      (thetaQ : ℝ)*(normalizedModel p tau mu).nStar := by ring
  have hbound := skewSupport_physical_selected_upper hp hp3 hs.v_lower hs.v_upper
    (by norm_num : (0 : ℝ) < 19/50) hmstar hA hratio hs.H_pos hs.H_lower hs.alpha_upper
    hs.g_pos hs.g_lower hs.mass_pos hr.1 hr.2 hs.y_pos hs.y_upper X Y hX
    (fun m => hs.y_lower.trans (hY.2.2.1 m)) hXp hY.2.1
    (fun m => hs.mass_lower.trans (hY.2.2.2 m))
  simpa only [selected0] using hbound

theorem original_physical_input1 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v281 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht0 : 0 < tau) (ht1 : tau ≤ 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : powerSum p X = 1) (i : Fin 3) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, ((2-mu)*selected1 B/(1 : ℝ)) *
      (∑ m, (Y m)^(p-2)*((1 : ℝ)*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p ((1 : ℝ) • X) ((normalizedModel p tau mu).nStar • Y) -
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) ((1 : ℝ) • X)) := by
  let B := actualBounds nodes
  let Y := positiveReferenceUnit p tau i
  have hY := positiveReferenceUnit_data (by linarith only [hp] : 0 < p) ht0 ht1 i
  have hmstar := reference_input_length_pos (p := p) (mu := mu) ht0 ht1
  have hA : 0 ≤ 2-mu := by linarith only [hmu]
  have hs := original_lower_scalars1 thetaQ p tau mu hinputs hcheck hshape hrequired hhalf
  have hr := original_root1 thetaQ p tau mu hinputs hcheck hshape
  have hratio : ((thetaQ : ℝ)*(normalizedModel p tau mu).nStar)*1 =
      (thetaQ : ℝ)*(normalizedModel p tau mu).nStar := mul_one _
  have hbound := skewSupport_physical_selected_lower hp hp3 hs.v_lower hs.v_upper
    (by norm_num : (0 : ℝ) < 1) hmstar hA hratio hs.H_pos hs.H_lower hs.alpha_upper
    hs.g_pos hs.g_lower hs.mass_pos hr.1 hr.2 X Y hX hY.1 hXp hY.2.1
    (fun m => hs.mass_lower.trans (hY.2.2.2 m))
  simpa only [selected1] using hbound

theorem original_physical_total {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,403⟩,⟨4,380⟩,⟨2,459⟩,⟨6,384⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v406 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (hmu : 0 ≤ mu)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : powerSum p X = 1) :
    let B := actualBounds nodes
    let Y := fun _m : Fin 3 => (normalizedModel p tau mu).a
    ∃ f : ℝ, (mu*selected2 B/1) * (∑ m, (Y m)^(p-2)*(1*(X m-Y m)-f*Y m)^2) ≤
      mu*(normSupportDefect p ((1 : ℝ) • X) ((1 : ℝ) • Y) -
        (thetaQ : ℝ)*normSupportDefect p ((1 : ℝ) • Y) ((1 : ℝ) • X)) := by
  let B := actualBounds nodes
  let Y := fun _m : Fin 3 => (normalizedModel p tau mu).a
  have hY := totalReferenceUnit_data (by linarith only [hp] : 0 < p)
  have hs := original_lower_scalars2 thetaQ p tau mu hinputs hcheck hshape hrequired hhalf
  have hr := original_root2 thetaQ p tau mu hinputs hcheck hshape
  have hratio : (thetaQ : ℝ)*1 = (thetaQ : ℝ)*1 := rfl
  have hbound := skewSupport_physical_selected_lower hp hp3 hs.v_lower hs.v_upper
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hmu hratio
    hs.H_pos hs.H_lower hs.alpha_upper hs.g_pos hs.g_lower hs.mass_pos hr.1 hr.2 X Y hX
    (fun _m => hY.1) hXp hY.2.2 (fun _m => hs.mass_lower.trans_eq hY.2.1.symm)
  simpa only [selected2] using hbound

end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
