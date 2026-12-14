/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.DirectPhysicalInput0
public import HlawkaSchatten.AboveExponent.Checks.DirectPhysicalInput1
public import HlawkaSchatten.AboveExponent.Checks.DirectPhysicalTotal
public import HlawkaSchatten.AboveExponent.Comparison.PhysicalLengthTransfer

/-! # The original direct common coefficients pay every closed physical input length -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

noncomputable def directDiagonal (B : Fin 754 → RatBounds) : ℝ := min (lo B 253) (lo B 505)
noncomputable def directOther (B : Fin 754 → RatBounds) : ℝ := min (lo B 373) (lo B 625)
noncomputable def directTotal (B : Fin 754 → RatBounds) : ℝ := lo B 746

theorem original_direct_common_positive {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards) :
    0 < directDiagonal (actualBounds nodes) ∧ 0 < directOther (actualBounds nodes) ∧
      0 < directTotal (actualBounds nodes) := by
  have hd := checked_guard_lower hcheck ⟨22,749⟩ (hrequired _ (by simp))
  have ho := checked_guard_lower hcheck ⟨23,752⟩ (hrequired _ (by simp))
  have hw := checked_guard_lower hcheck ⟨24,753⟩ (hrequired _ (by simp))
  change (0 : ℝ) < ((boundsAt nodes 749).lo : ℝ) at hd
  change (0 : ℝ) < ((boundsAt nodes 752).lo : ℝ) at ho
  change (0 : ℝ) < ((boundsAt nodes 753).lo : ℝ) at hw
  exact ⟨hd.trans_le (bound_749 thetaQ p tau mu hinputs hcheck hshape).1,
    ho.trans_le (bound_752 thetaQ p tau mu hinputs hcheck hshape).1,
    hw.trans_le (bound_753 thetaQ p tau mu hinputs hcheck hshape).1⟩

private theorem direct_coordinate_weaken {n E : ℝ} (c k X Y : Fin 3 → ℝ)
    (hc : ∀ m, c m ≤ k m)
    (hb : ∃ f : ℝ, (∑ m, k m*(n*(X m-Y m)-f*Y m)^2) ≤ E) :
    ∃ f : ℝ, (∑ m, c m*(n*(X m-Y m)-f*Y m)^2) ≤ E := by
  obtain ⟨f,hf⟩ := hb
  exact ⟨f,(Finset.sum_le_sum (fun m _ =>
    mul_le_mul_of_nonneg_right (hc m) (sq_nonneg _))).trans hf⟩

theorem original_direct_uniform_input {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar0 : ∀ g ∈ ([⟨12,128⟩,⟨11,140⟩,⟨10,149⟩] : List NamedGuard), g ∈ guards)
    (hscalar1 : ∀ g ∈ ([⟨12,380⟩,⟨11,392⟩,⟨10,401⟩] : List NamedGuard), g ∈ guards)
    (hcommon : ∀ g ∈ ([⟨22,749⟩,⟨23,752⟩,⟨24,753⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 2 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : powerSum p X = 1) (i : Fin 3)
    {n : ℝ} (hn0 : (19/50 : ℝ) ≤ n) (hn1 : n ≤ 1) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, (∑ m, (if m=i then directDiagonal B else directOther B)*
      (n*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p (n • X) ((normalizedModel p tau mu).nStar • Y)-
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) (n • X)) := by
  let B := actualBounds nodes
  let Y := positiveReferenceUnit p tau i
  let c := fun m : Fin 3 => if m=i then directDiagonal B else directOther B
  have ht0 : 0 < tau := ht.1
  have hp0 : 0 < p := by linarith only [hp]
  have hpos := original_direct_common_positive thetaQ p tau mu hinputs hcheck hshape hcommon
  have hc (m : Fin 3) : 0 < c m := by
    dsimp only [c]
    split_ifs
    · exact hpos.1
    · exact hpos.2.1
  have hY := positiveReferenceUnit_data hp0 ht.1 ht.2.le i
  have hmstar : 0 < (normalizedModel p tau mu).nStar := by
    change 0 < (3 : ℝ)^(-1/p)/((2-tau)*(2+tau^p)^(-1/p))
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (by linarith only [ht.2]) (Real.rpow_pos_of_pos (by positivity) _))
  have hc0 (m : Fin 3) : c m ≤ if m=i then lo B 253 else lo B 373 := by
    dsimp only [c,directDiagonal,directOther]
    split_ifs <;> exact min_le_left _ _
  have hc1 (m : Fin 3) : c m ≤ if m=i then lo B 505 else lo B 625 := by
    dsimp only [c,directDiagonal,directOther]
    split_ifs <;> exact min_le_right _ _
  have hleft := direct_coordinate_weaken c (fun m => if m=i then lo B 253 else lo B 373) X Y hc0
    (original_direct_physical_input0 thetaQ p tau mu hinputs hcheck hshape hbase hscalar0 hfloor
      hp0 ht hmu X hX hXp i)
  have hright := direct_coordinate_weaken c (fun m => if m=i then lo B 505 else lo B 625) X Y hc1
    (original_direct_physical_input1 thetaQ p tau mu hinputs hcheck hshape hbase hscalar1 hfloor
      hp0 ht hmu X hX hXp i)
  exact physical_curvature_length_transfer hp (by norm_num : (0 : ℝ) < 19/50) hn0 hn1
    hmstar c X Y hc hY.1 hXp hY.2.1 hleft hright

theorem original_direct_uniform_total {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p,tau,mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : directTemplateCheck nodes thetaQ = true)
    (hbase : ∀ g ∈ ([⟨27,11⟩,⟨34,22⟩,⟨29,47⟩] : List NamedGuard), g ∈ guards)
    (hscalar : ∀ g ∈ ([⟨12,626⟩,⟨11,633⟩,⟨10,642⟩] : List NamedGuard), g ∈ guards)
    (hfloor : (3 : ℝ) ≤ lo (actualBounds nodes) 0)
    (hp : 0 < p) (ht : tau ∈ Ioo (0 : ℝ) 1) (hmu : 0 ≤ mu)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : powerSum p X = 1) :
    ∃ gamma : ℝ, directTotal (actualBounds nodes)*(∑ m, (X m-(normalizedModel p tau mu).a-gamma)^2) ≤
      mu*(normSupportDefect p X (fun _m : Fin 3 => (normalizedModel p tau mu).a)-
        (thetaQ : ℝ)*normSupportDefect p (fun _m : Fin 3 => (normalizedModel p tau mu).a) X) := by
  obtain ⟨gamma,hg⟩ := original_direct_physical_total thetaQ p tau mu hinputs hcheck hshape
    hbase hscalar hfloor hp ht hmu X hX hXp
  exact ⟨gamma,by simpa only [directTotal,Finset.mul_sum,one_smul] using hg⟩

end HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
