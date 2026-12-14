/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectScalarConditions
public import HlawkaSchatten.AboveExponent.Checks.DirectBaseDomains
public import HlawkaSchatten.AboveExponent.Comparison.PhysicalDirectLower
public import HlawkaSchatten.AboveExponent.Comparison.ReferenceUnit

/-! # The original direct source pays the physical total-row curvature -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

theorem original_direct_physical_total {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 0 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : 0 ≤ mu)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : powerSum p X = 1) :
    let B := actualBounds nodes
    let Y := fun _m : Fin 3 => (normalizedModel p tau mu).a
    ∃ gamma : ℝ, (∑ m, lo B 746*(X m-Y m-gamma)^2) ≤
      mu*(normSupportDefect p ((1 : ℝ) • X) ((1 : ℝ) • Y)-
        (thetaQ : ℝ)*normSupportDefect p ((1 : ℝ) • Y) ((1 : ℝ) • X)) := by
  let B := actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := fun _m : Fin 3 => cy.a
  let Y0 := fun _m : Fin 3 => lo B 11
  let k := fun _m : Fin 3 => directValue p (thetaQ : ℝ) (lo B 11) (lo B 0) (hi B 0)
  have hb := original_direct_base_domains thetaQ p tau mu hinputs hcheck hshape hbase hp ht
  have hs := original_direct_total_domains thetaQ p tau mu hinputs hcheck hshape
    (hscalar _ (by simp)) (hscalar _ (by simp)) (hscalar _ (by simp))
  have hy := totalReferenceUnit_data hp
  have hY : ∀ m, 0 < Y m := fun _ => hy.1
  have hY0 : ∀ m, 0 < Y0 m := fun _ => hb.a_pos
  have hY0Y : ∀ m, Y0 m ≤ Y m := fun _ => hb.a_lower
  have hk (m : Fin 3) : k m ≤ min ((p-1-(thetaQ : ℝ))*(Y0 m)^(p-2)/p)
      ((p-1)*(powerRemainder (hi B 0) 1 (Y0 m)/(hi B 0-1)-
        (thetaQ : ℝ)*(powerRemainder (lo B 0) (Y0 m) 1/(lo B 0-1)))) := by
    simpa only [mul_div_assoc] using le_of_eq (directValue_eq_remainders (by linarith only [hfloor])
      (by linarith only [hfloor,hb.e_p,hb.p_E]) hb.a_pos hb.a_upper)
  have hratio : (thetaQ : ℝ)*1 = (thetaQ : ℝ)*1 := rfl
  obtain ⟨f,hf⟩ := skewSupport_physical_direct_cell_lower hfloor hb.e_p hb.p_E hs.v_pos.le hs.v_upper hs.mean
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hmu
    hratio X Y Y0 k hX hY hY0 hY0Y hXp hy.2.2 hk
  have hc : lo B 746 ≤ mu*directValue p (thetaQ : ℝ) (lo B 11) (lo B 0) (hi B 0) :=
    (bound_746 thetaQ p tau mu hinputs hcheck hshape).1
  refine ⟨f*cy.a, le_trans ?_ hf⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun m _ =>
    mul_le_mul_of_nonneg_right hc (sq_nonneg (X m-Y m-f*cy.a)))
  simpa only [Y, k, one_mul, div_one] using hh

end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
