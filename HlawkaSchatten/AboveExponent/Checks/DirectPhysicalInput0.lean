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

/-! # The original direct source pays the physical lower own-length input endpoint -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

theorem original_direct_physical_input0 {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 0 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : powerSum p X = 1) (i : Fin 3) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, (∑ m, (if m=i then lo B 253 else lo B 373)*
      ((19/50 : ℝ)*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p ((19/50 : ℝ) • X) ((normalizedModel p tau mu).nStar • Y)-
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) ((19/50 : ℝ) • X)) := by
  have ht0 : 0 < tau := ht.1
  let B := actualBounds nodes
  let cy := normalizedModel p tau mu
  let Y := positiveReferenceUnit p tau i
  let Y0 := fun m : Fin 3 => if m=i then lo B 47 else lo B 22
  let v := (thetaQ : ℝ)*cy.nStar/(19/50)
  let k := fun m => directValue p v (Y0 m) (lo B 0) (hi B 0)
  have hb := original_direct_base_domains thetaQ p tau mu hinputs hcheck hshape hbase hp ht
  have hs := original_direct_input0_domains thetaQ p tau mu hinputs hcheck hshape
    (hscalar _ (by simp)) (hscalar _ (by simp)) (hscalar _ (by simp))
  have hy := positiveReferenceUnit_data hp ht.1 ht.2.le i
  have hnstar : 0 < cy.nStar := by
    change 0 < (3 : ℝ)^(-1/p)/((2-tau)*(2+tau^p)^(-1/p))
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (by linarith only [ht.2]) (Real.rpow_pos_of_pos (by positivity) _))
  have hY0 (m : Fin 3) : 0 < Y0 m := by
    dsimp only [Y0]
    split_ifs
    · exact hb.d_pos
    · exact hb.u_pos
  have hY0Y (m : Fin 3) : Y0 m ≤ Y m := by
    change (if m=i then lo B 47 else lo B 22) ≤
      if m=i then (normalizedModel p tau 0).d else (normalizedModel p tau 0).u
    split_ifs
    · exact hb.d_lower
    · exact hb.u_lower
  have hY01 (m : Fin 3) : Y0 m < 1 := by
    dsimp only [Y0]
    split_ifs
    · exact hb.d_upper
    · exact hb.u_upper
  have hk (m : Fin 3) : k m ≤ min ((p-1-v)*(Y0 m)^(p-2)/p)
      ((p-1)*(powerRemainder (hi B 0) 1 (Y0 m)/(hi B 0-1)-
        v*(powerRemainder (lo B 0) (Y0 m) 1/(lo B 0-1)))) := by
    simpa only [mul_div_assoc] using le_of_eq (directValue_eq_remainders (by linarith only [hfloor])
      (by linarith only [hfloor,hb.e_p,hb.p_E]) (hY0 m) (hY01 m))
  have hratio : v*(19/50 : ℝ) = (thetaQ : ℝ)*cy.nStar := by dsimp only [v]; ring
  obtain ⟨f,hf⟩ := skewSupport_physical_direct_cell_lower hfloor hb.e_p hb.p_E hs.v_pos.le hs.v_upper hs.mean
    (by norm_num : (0 : ℝ) < 19/50) hnstar (by linarith only [hmu] : 0 ≤ 2-mu)
    hratio X Y Y0 k hX hy.1 hY0 hY0Y hXp hy.2.1 hk
  have hc (m : Fin 3) : (if m=i then lo B 253 else lo B 373) ≤ (2-mu)*k m/(19/50) := by
    by_cases hm : m=i
    · have hh := (bound_253 thetaQ p tau mu hinputs hcheck hshape).1
      change lo B 253 ≤ ((2-mu)/(19/50))*directValue p v (lo B 47) (lo B 0) (hi B 0) at hh
      simp only [k, Y0, if_pos hm]
      change lo B 253 ≤ (2-mu)*directValue p v (lo B 47) (lo B 0) (hi B 0)/(19/50)
      nlinarith only [hh]
    · have hh := (bound_373 thetaQ p tau mu hinputs hcheck hshape).1
      change lo B 373 ≤ ((2-mu)/(19/50))*directValue p v (lo B 22) (lo B 0) (hi B 0) at hh
      simp only [k, Y0, if_neg hm]
      change lo B 373 ≤ (2-mu)*directValue p v (lo B 22) (lo B 0) (hi B 0)/(19/50)
      nlinarith only [hh]
  refine ⟨f, le_trans ?_ hf⟩
  exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hc m) (sq_nonneg _)

end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
