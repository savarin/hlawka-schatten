/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.UnitAlignmentLower
public import HlawkaSchatten.AboveExponent.Comparison.ReferenceBinding

/-! # The original physical alignment has its minimum-coordinate lower bound -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set

private theorem alignment_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < lpNorm p v) : powerSum p (fun m => v m/lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']

theorem actual_cyclic_alignment_lower {p tau : ℝ} (hp : 2 < p)
    (ht : tau ∈ Ioo (1/2 : ℝ) 1) (X : SharpTriple p)
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m) :
    3*(normalizedModel p tau 0).nStar*(normalizedModel p tau 0).d-1 ≤
      comparisonAlignment p X (cyclicReference p tau) := by
  let cy := normalizedModel p tau 0
  have hp0 : 0 < p := by linarith only [hp]
  have ht0 : 0 < tau := by linarith only [ht.1]
  have ht2 : tau < 2 := by linarith only [ht.2]
  have hu : 0 < cy.u := Real.rpow_pos_of_pos (by change 0 < 2+tau^p; positivity) _
  have hd : 0 ≤ cy.d := by change 0 ≤ tau*cy.u; positivity
  have hdu : cy.d ≤ cy.u := by
    change tau*cy.u ≤ cy.u
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2.le hu.le
  have hr := cyclicReference_norms hp ht
  have hn : 0 < cy.nStar := by
    change 0 < (normalizedModel p tau 0).nStar
    rw [normalized_reference_input_length hp ht]
    exact hr.2.1
  have hrow (i : Fin 3) : cy.nStar*cy.d ≤
      ∑ m, powerGradient p (X.inputs i m/lpNorm p (X.inputs i))*cyclicReference p tau i m := by
    let U := fun m => X.inputs i m/lpNorm p (X.inputs i)
    have hUp : powerSum p U = 1 := alignment_normalized_unit hp0 _ (X.input_pos i)
    have hUd : U i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hdiag i) (X.input_pos i).le
    have hUo (m : Fin 3) (hm : m ≠ i) : 0 ≤ U m :=
      div_nonneg (hother i m hm) (X.input_pos i).le
    have hh := mul_le_mul_of_nonneg_left
      (unit_signed_support_lower hp hd hdu U hUp i hUd hUo) hn.le
    rw [← normalized_reference_rows (p := p) (mu := 0) ht0 ht2 i]
    simpa only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, U, cy, mul_assoc, mul_left_comm, mul_comm] using hh
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have htY : 0 < lpNorm p (stationarityTotal (cyclicReference p tau)) := by
    rw [hr.2.2.2.2.1]
    norm_num
  have htX : 0 < lpNorm p (stationarityTotal X.inputs) := by rw [X.total_one]; norm_num
  have htotal := normSupportDefect_nonneg hp (stationarityTotal (cyclicReference p tau))
    (stationarityTotal X.inputs) htY htX
  rw [normSupportDefect, hr.2.2.2.2.1, X.total_one] at htotal
  simp only [div_one] at htotal
  change 3*cy.nStar*cy.d-1 ≤ comparisonAlignment p X (cyclicReference p tau)
  unfold comparisonAlignment
  simp only [Fin.sum_univ_three] at hsum htotal ⊢
  linarith only [hsum, htotal]

end HlawkaSchatten.AboveExponent
