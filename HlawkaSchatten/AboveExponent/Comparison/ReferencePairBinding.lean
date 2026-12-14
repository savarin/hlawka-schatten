/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.ReferenceBinding
public import HlawkaSchatten.AboveExponent.Comparison.CyclicCoordinates
public import HlawkaSchatten.AboveExponent.Comparison.LargePairVectors

/-! # The actual cyclic complementary pair has the same normalized PStar reference -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set

noncomputable def normalizedPairUnit (p tau : ℝ) (i m : Fin 3) : ℝ :=
  if m=i then (normalizedModel p tau 0).C else (normalizedModel p tau 0).r*(normalizedModel p tau 0).C

theorem normalized_pair_scale {p tau : ℝ} (ht0 : 0 < tau) (ht1 : tau < 1) :
    (normalizedModel p tau 0).PStar*(normalizedModel p tau 0).C = 2*cyclicReferenceScale p tau := by
  have hr : 0 ≤ (1-tau)/2 := by linarith only [ht1]
  have hC : 0 < (1+2*((1-tau)/2)^p)^(-1/p) := Real.rpow_pos_of_pos (by positivity) _
  have hroot : 0 < (3 : ℝ)^(1/p) := Real.rpow_pos_of_pos (by norm_num) _
  have ha := normalized_reference_a p tau 0
  change (3 : ℝ)^(-1/p) = 1/(3 : ℝ)^(1/p) at ha
  change (2*(3 : ℝ)^(-1/p)/((2-tau)*(1+2*((1-tau)/2)^p)^(-1/p)))*
      (1+2*((1-tau)/2)^p)^(-1/p) = 2*(1/((3 : ℝ)^(1/p)*(2-tau)))
  rw [ha]
  field_simp [hC.ne', hroot.ne', (by linarith only [ht1] : 2-tau ≠ 0)]
  <;> ring

theorem normalized_reference_pair_rows {p tau : ℝ} (ht0 : 0 < tau) (ht1 : tau < 1) (i : Fin 3) :
    stationarityPair (cyclicReference p tau) i =
      (normalizedModel p tau 0).PStar • normalizedPairUnit p tau i := by
  let C := (normalizedModel p tau 0).C
  let r := (normalizedModel p tau 0).r
  let P := (normalizedModel p tau 0).PStar
  have hscale : P*C = 2*cyclicReferenceScale p tau := normalized_pair_scale (p := p) ht0 ht1
  have hother : P*(r*C) = (1-tau)*cyclicReferenceScale p tau := by
    calc
      _ = r*(P*C) := by ring
      _ = _ := by rw [hscale]; change ((1-tau)/2)*(2*cyclicReferenceScale p tau) = _; ring
  change stationarityPair (cyclicReference p tau) i =
    P • (fun m : Fin 3 => if m=i then C else r*C)
  fin_cases i <;> ext m <;> fin_cases m <;>
    norm_num [stationarityPair, stationarityTotal, cyclicReference, Fin.sum_univ_three,
      Pi.smul_apply, smul_eq_mul] <;> nlinarith only [hscale, hother]

theorem normalized_pair_cyclic_coordinates (p tau : ℝ) (i : Fin 3) :
    cyclicCoordinates i (normalizedPairUnit p tau i) =
      largePairReference (normalizedModel p tau 0).r (normalizedModel p tau 0).C := by
  ext m
  fin_cases i <;> fin_cases m <;>
    simp [cyclicCoordinates, normalizedPairUnit, projectionNext, projectionPrev, largePairReference]

theorem normalizedPairUnit_norm {p tau : ℝ} (hp : 0 < p) (ht1 : tau ≤ 1) (i : Fin 3) :
    lpNorm p (normalizedPairUnit p tau i) = 1 := by
  rw [← cyclicCoordinates_norm p i, normalized_pair_cyclic_coordinates]
  exact largePairReference_norm hp (by change 0 ≤ (1-tau)/2; linarith only [ht1]) rfl

theorem normalized_reference_pair_length {p tau : ℝ} (hp : 2 < p)
    (ht : tau ∈ Ioo (1/2 : ℝ) 1) :
    (normalizedModel p tau 0).PStar = cyclicReferencePairLength p tau := by
  have ht0 : 0 < tau := by linarith only [ht.1]
  have hr : 0 ≤ (1-tau)/2 := by linarith only [ht.2]
  have hP : 0 < (normalizedModel p tau 0).PStar := by
    change 0 < 2*(3 : ℝ)^(-1/p)/((2-tau)*(1+2*((1-tau)/2)^p)^(-1/p))
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
      (mul_pos (by linarith only [ht.2]) (Real.rpow_pos_of_pos (by positivity) _))
  have hh : lpNorm p (stationarityPair (cyclicReference p tau) 0) = (normalizedModel p tau 0).PStar := by
    rw [normalized_reference_pair_rows (p := p) ht0 ht.2 0,
      lpNorm_smul (by linarith only [hp] : 0 < p), normalizedPairUnit_norm (by linarith only [hp]) ht.2.le,
      abs_of_pos hP, mul_one]
  exact hh.symm.trans ((cyclicReference_norms hp ht).2.2.2.2.2.2 0)

end HlawkaSchatten.AboveExponent
