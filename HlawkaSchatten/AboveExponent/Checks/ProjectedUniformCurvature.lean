/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ProjectedCommonCoefficients
public import HlawkaSchatten.AboveExponent.Comparison.PhysicalLengthTransfer

/-! # Common physical curvature for every closed input length and the actual total -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph NormalizedModelFrame SourceTemplate
set_option maxRecDepth 65536

private theorem coordinate_curvature_weaken {p n k E : ℝ} (c X Y : Fin 3 → ℝ)
    (hc : ∀ i, c i ≤ k*(Y i)^(p-2))
    (hb : ∃ f : ℝ, k*(∑ i, (Y i)^(p-2)*(n*(X i-Y i)-f*Y i)^2) ≤ E) :
    ∃ f : ℝ, (∑ i, c i*(n*(X i-Y i)-f*Y i)^2) ≤ E := by
  obtain ⟨f, hf⟩ := hb
  refine ⟨f, le_trans ?_ hf⟩
  calc
    _ ≤ ∑ i, k*(Y i)^(p-2)*(n*(X i-Y i)-f*Y i)^2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring

theorem original_uniform_input {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired0 : ∀ g ∈ ([⟨0,157⟩,⟨4,134⟩,⟨2,193⟩,⟨7,142⟩,⟨8,47⟩,⟨9,206⟩] : List NamedGuard), g ∈ guards)
    (hrequired1 : ∀ g ∈ ([⟨0,278⟩,⟨4,255⟩,⟨2,334⟩,⟨6,259⟩] : List NamedGuard), g ∈ guards)
    (hrequiredC : ∀ g ∈ ([⟨22,498⟩,⟨23,501⟩,⟨24,502⟩] : List NamedGuard), g ∈ guards)
    (hhalf0 : 0 ≤ v160 (actualBounds nodes) thetaQ p tau mu)
    (hhalf1 : 0 ≤ v281 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (ht0 : 0 < tau) (ht1 : tau ≤ 1) (hmu : mu ≤ 1)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : powerSum p X = 1) (i : Fin 3)
    {n : ℝ} (hn0 : (19/50 : ℝ) ≤ n) (hn1 : n ≤ 1) :
    let B := actualBounds nodes
    let Y := positiveReferenceUnit p tau i
    ∃ f : ℝ, (∑ m, (if m=i then projectedDiagonal B else projectedOther B)*
      (n*(X m-Y m)-f*Y m)^2) ≤
      (2-mu)*(normSupportDefect p (n • X) ((normalizedModel p tau mu).nStar • Y) -
        (thetaQ : ℝ)*normSupportDefect p ((normalizedModel p tau mu).nStar • Y) (n • X)) := by
  let B := actualBounds nodes
  let Y := positiveReferenceUnit p tau i
  let c := fun m : Fin 3 => if m=i then projectedDiagonal B else projectedOther B
  have hpos := original_common_coefficients_positive thetaQ p tau mu hinputs hcheck hshape hrequiredC
  have hc (m : Fin 3) : 0 < c m := by
    dsimp only [c]
    split_ifs
    · exact hpos.1
    · exact hpos.2.1
  have hY := positiveReferenceUnit_data (by linarith only [hp] : 0 < p) ht0 ht1 i
  have hmstar : 0 < (normalizedModel p tau mu).nStar := by
    change 0 < (3 : ℝ)^(-1/p) / ((2-tau)*(2+tau^p)^(-1/p))
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (by linarith only [ht1]) (Real.rpow_pos_of_pos (by positivity) _))
  have hleft := coordinate_curvature_weaken c X Y
    (fun m => original_input_coefficient0 thetaQ p tau mu hinputs hcheck hshape i m)
    (original_physical_input0 thetaQ p tau mu hinputs hcheck hshape hrequired0 hhalf0
      hp hp3 ht0 ht1 hmu X hX hXp i)
  have hright := coordinate_curvature_weaken c X Y
    (fun m => original_input_coefficient1 thetaQ p tau mu hinputs hcheck hshape i m)
    (original_physical_input1 thetaQ p tau mu hinputs hcheck hshape hrequired1 hhalf1
      hp hp3 ht0 ht1 hmu X hX hXp i)
  exact physical_curvature_length_transfer hp (by norm_num : (0 : ℝ) < 19/50) hn0 hn1
    hmstar c X Y hc hY.1 hXp hY.2.1 hleft hright

theorem original_uniform_total {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (thetaQ : ℚ) (p tau mu : ℝ) (hinputs : List.Forall₂ Contains I [p, tau, mu])
    (hcheck : graphCheck I nodes guards = true) (hshape : projectedTemplateCheck nodes thetaQ = true)
    (hrequired : ∀ g ∈ ([⟨0,403⟩,⟨4,380⟩,⟨2,459⟩,⟨6,384⟩] : List NamedGuard), g ∈ guards)
    (hhalf : 0 ≤ v406 (actualBounds nodes) thetaQ p tau mu)
    (hp : 2 < p) (hp3 : p ≤ 3) (hmu : 0 ≤ mu)
    (X : Fin 3 → ℝ) (hX : ∀ m, 0 ≤ X m) (hXp : powerSum p X = 1) :
    ∃ gamma : ℝ, projectedTotal (actualBounds nodes)*
      (∑ m, (X m-(normalizedModel p tau mu).a-gamma)^2) ≤
      mu*(normSupportDefect p X (fun _m : Fin 3 => (normalizedModel p tau mu).a) -
        (thetaQ : ℝ)*normSupportDefect p (fun _m : Fin 3 => (normalizedModel p tau mu).a) X) := by
  let B := actualBounds nodes
  let a := (normalizedModel p tau mu).a
  have hc := original_total_coefficient thetaQ p tau mu hinputs hcheck hshape
  have hb := original_physical_total thetaQ p tau mu hinputs hcheck hshape hrequired hhalf
    hp hp3 hmu X hX hXp
  obtain ⟨f, hf⟩ := hb
  refine ⟨f*a, le_trans ?_ (by simpa only [one_smul] using hf)⟩
  calc
    _ = ∑ m : Fin 3, projectedTotal B*(X m-a-f*a)^2 := Finset.mul_sum _ _ _
    _ ≤ ∑ m : Fin 3, (mu*selected2 B*a^(p-2))*(X m-a-f*a)^2 :=
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = (mu*selected2 B/1)*(∑ m : Fin 3, a^(p-2)*(1*(X m-a)-f*a)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _hm
      ring

end HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
