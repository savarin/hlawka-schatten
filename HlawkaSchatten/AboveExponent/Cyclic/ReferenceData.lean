/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Cyclic.StationaryTrial
public import HlawkaSchatten.AboveExponent.Comparison.Costs

/-!
# The actual normalized cyclic reference

This is a plain triple, not an actual SharpTriple. Its jet inputs are
conditional. The main-constant bridge needs only positive cost-zero data.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

noncomputable def cyclicReferenceScale (p tau : ℝ) : ℝ :=
  1 / ((3 : ℝ) ^ (1 / p) * (2 - tau))

noncomputable def cyclicReference (p tau : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i m => cyclicReferenceScale p tau * (if i = m then -tau else 1)

noncomputable def cyclicReferenceInputLength (p tau : ℝ) : ℝ :=
  cyclicA p tau * cyclicReferenceScale p tau

noncomputable def cyclicReferencePairLength (p tau : ℝ) : ℝ :=
  cyclicB p tau * cyclicReferenceScale p tau

private theorem reference_row_0 (p tau : ℝ) :
    cyclicReference p tau 0 = cyclicReferenceScale p tau • cyclicX tau := by
  ext m
  fin_cases m <;> simp [cyclicReference, cyclicX, Pi.smul_apply, smul_eq_mul]

private theorem reference_row_1 (p tau : ℝ) :
    cyclicReference p tau 1 = cyclicReferenceScale p tau • cyclicY tau := by
  ext m
  fin_cases m <;> simp [cyclicReference, cyclicY, Pi.smul_apply, smul_eq_mul]

private theorem reference_row_2 (p tau : ℝ) :
    cyclicReference p tau 2 = cyclicReferenceScale p tau • cyclicZ tau := by
  ext m
  fin_cases m <;> simp [cyclicReference, cyclicZ, Pi.smul_apply, smul_eq_mul]

private theorem reference_pair_shape (p tau : ℝ) (i m : Fin 3) :
    stationarityPair (cyclicReference p tau) i m =
      cyclicReferenceScale p tau * (if i = m then 2 else 1 - tau) := by
  fin_cases i <;> fin_cases m <;>
    simp [stationarityPair, stationarityTotal, cyclicReference, Fin.sum_univ_three] <;> ring

private theorem reference_pair_0 (p tau : ℝ) :
    stationarityPair (cyclicReference p tau) 0 =
      cyclicReferenceScale p tau • (cyclicY tau + cyclicZ tau) := by
  ext m
  fin_cases m <;> simp [reference_pair_shape, cyclicY, cyclicZ, Pi.smul_apply, smul_eq_mul] <;> ring <;> simp

private theorem reference_pair_1 (p tau : ℝ) :
    stationarityPair (cyclicReference p tau) 1 =
      cyclicReferenceScale p tau • (cyclicX tau + cyclicZ tau) := by
  ext m
  fin_cases m <;> simp [reference_pair_shape, cyclicX, cyclicZ, Pi.smul_apply, smul_eq_mul] <;> ring <;> simp

private theorem reference_pair_2 (p tau : ℝ) :
    stationarityPair (cyclicReference p tau) 2 =
      cyclicReferenceScale p tau • (cyclicX tau + cyclicY tau) := by
  ext m
  fin_cases m <;> simp [reference_pair_shape, cyclicX, cyclicY, Pi.smul_apply, smul_eq_mul] <;> ring <;> simp

private theorem reference_total {p tau : ℝ} (ht : 0 < 2 - tau) :
    stationarityTotal (cyclicReference p tau) =
      (fun _ : Fin 3 => 1 / (3 : ℝ) ^ (1 / p)) := by
  have hr : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  ext m
  fin_cases m <;> simp [stationarityTotal, cyclicReference, Fin.sum_univ_three]
  all_goals unfold cyclicReferenceScale
  all_goals field_simp [hr.ne', ht.ne'] <;> ring

private theorem pair_size_eq_sum (p : ℝ) (X : Fin 3 → Fin 3 → ℝ) :
    pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) = ∑ i, lpNorm p (stationarityPair X i) := by
  have h0 : stationarityPair X 0 = X 1 + X 2 := by
    ext m
    simp [stationarityPair, stationarityTotal, Fin.sum_univ_three] <;> ring
  have h1 : stationarityPair X 1 = X 0 + X 2 := by
    ext m
    simp [stationarityPair, stationarityTotal, Fin.sum_univ_three] <;> ring
  have h2 : stationarityPair X 2 = X 0 + X 1 := by
    ext m
    simp [stationarityPair, stationarityTotal, Fin.sum_univ_three] <;> ring
  rw [Fin.sum_univ_three, h0, h1, h2]
  unfold pairSizeSum
  ring

theorem cyclicReference_norms {p tau : ℝ} (hp : 2 < p)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1) :
    0 < cyclicReferenceScale p tau ∧
      0 < cyclicReferenceInputLength p tau ∧
      0 < cyclicReferencePairLength p tau ∧
      stationarityTotal (cyclicReference p tau) = (fun _ : Fin 3 => 1 / (3 : ℝ) ^ (1 / p)) ∧
      lpNorm p (stationarityTotal (cyclicReference p tau)) = 1 ∧
      (∀ i : Fin 3, lpNorm p (cyclicReference p tau i) = cyclicReferenceInputLength p tau) ∧
      (∀ i : Fin 3, lpNorm p (stationarityPair (cyclicReference p tau) i) =
        cyclicReferencePairLength p tau) := by
  have hp0 : 0 < p := by linarith
  have ht0 : 0 ≤ tau := by linarith [ht.1]
  have htwo : 0 < 2 - tau := by linarith [ht.2]
  have hr : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < cyclicReferenceScale p tau := one_div_pos.mpr (mul_pos hr htwo)
  have ha : 0 < cyclicA p tau := cyclicA_pos ht0
  have hb : 0 < cyclicB p tau := by unfold cyclicB; positivity
  have htotal := reference_total (p := p) htwo
  have htotalNorm : lpNorm p (stationarityTotal (cyclicReference p tau)) = 1 := by
    rw [htotal, lpNorm_const hp0]
    simp only [Fintype.card_fin, Real.norm_eq_abs]
    rw [abs_of_pos (one_div_pos.mpr hr)]
    field_simp
    norm_num
  have hInput : ∀ i : Fin 3, lpNorm p (cyclicReference p tau i) =
      cyclicReferenceInputLength p tau := by
    intro i
    fin_cases i
    · change lpNorm p (cyclicReference p tau 0) = _
      rw [reference_row_0, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicX ht0]
      exact mul_comm _ _
    · change lpNorm p (cyclicReference p tau 1) = _
      rw [reference_row_1, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicY ht0]
      exact mul_comm _ _
    · change lpNorm p (cyclicReference p tau 2) = _
      rw [reference_row_2, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicZ ht0]
      exact mul_comm _ _
  have hPair : ∀ i : Fin 3, lpNorm p (stationarityPair (cyclicReference p tau) i) =
      cyclicReferencePairLength p tau := by
    intro i
    fin_cases i
    · change lpNorm p (stationarityPair (cyclicReference p tau) 0) = _
      rw [reference_pair_0, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicYZ]
      exact mul_comm _ _
    · change lpNorm p (stationarityPair (cyclicReference p tau) 1) = _
      rw [reference_pair_1, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicXZ]
      exact mul_comm _ _
    · change lpNorm p (stationarityPair (cyclicReference p tau) 2) = _
      rw [reference_pair_2, lpNorm_smul hp0, abs_of_pos hc, lpNorm_cyclicXY]
      exact mul_comm _ _
  exact ⟨hc, mul_pos ha hc, mul_pos hb hc, htotal, htotalNorm, hInput, hPair⟩

theorem cyclicReference_cost_eq {p tau : ℝ} (hp : 2 < p) (ell : ℝ)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1) (hcost : cyclicCostPerInput p ell tau = 0) :
    pairSizeSum (lpNorm p) (cyclicReference p tau 0) (cyclicReference p tau 1)
        (cyclicReference p tau 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (cyclicReference p tau 0)
        (cyclicReference p tau 1) (cyclicReference p tau 2) +
      ell * lpNorm p (stationarityTotal (cyclicReference p tau)) := by
  rcases cyclicReference_norms hp ht with ⟨hc, _hn, _hP, _htotal, hT, hn, hP⟩
  have hsumN : inputSizeSum (lpNorm p) (cyclicReference p tau 0)
      (cyclicReference p tau 1) (cyclicReference p tau 2) =
      3 * cyclicReferenceInputLength p tau := by
    unfold inputSizeSum
    rw [hn 0, hn 1, hn 2]
    ring
  have hsumP : pairSizeSum (lpNorm p) (cyclicReference p tau 0)
      (cyclicReference p tau 1) (cyclicReference p tau 2) =
      3 * cyclicReferencePairLength p tau := by
    rw [pair_size_eq_sum, Fin.sum_univ_three, hP 0, hP 1, hP 2]
    ring
  rw [hsumP, hsumN, hT]
  unfold cyclicReferenceInputLength cyclicReferencePairLength
  have hscale : cyclicReferenceScale p tau * (3 : ℝ) ^ (1 / p) * (2 - tau) = 1 := by
    unfold cyclicReferenceScale
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 / p)).ne',
      (show 2 - tau ≠ 0 by linarith [ht.2])]
  have he : 3 * cyclicReferenceScale p tau * cyclicCostPerInput p ell tau =
      (2 - ell) * (3 * (cyclicA p tau * cyclicReferenceScale p tau)) +
        ell * (cyclicReferenceScale p tau * (3 : ℝ) ^ (1 / p) * (2 - tau)) -
        3 * (cyclicB p tau * cyclicReferenceScale p tau) := by
    unfold cyclicCostPerInput
    ring
  rw [hcost, hscale] at he
  linarith only [he]

theorem cyclicReference_stationarity {p tau : ℝ} (hp : 2 < p) (ell : ℝ)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1)
    (hcost : cyclicCostPerInput p ell tau = 0) (hslope : cyclicCostSlope p ell tau = 0) :
    ∀ i m : Fin 3,
      (2 - ell) * powerGradient p (cyclicReference p tau i m / lpNorm p (cyclicReference p tau i)) +
        ell * powerGradient p (stationarityTotal (cyclicReference p tau) m /
          lpNorm p (stationarityTotal (cyclicReference p tau))) =
      powerGradient p (stationarityPair (cyclicReference p tau) (projectionNext i) m /
        lpNorm p (stationarityPair (cyclicReference p tau) (projectionNext i))) +
      powerGradient p (stationarityPair (cyclicReference p tau) (projectionPrev i) m /
        lpNorm p (stationarityPair (cyclicReference p tau) (projectionPrev i))) := by
  rcases cyclicReference_norms hp ht with ⟨hc, _hn, _hP, htotal, hT, hn, hP⟩
  have ha : 0 < cyclicA p tau := cyclicA_pos (by linarith [ht.1])
  have hb : 0 < cyclicB p tau := by unfold cyclicB; positivity
  let a := 1 / (3 : ℝ) ^ (1 / p)
  let u := 1 / cyclicA p tau
  let d := tau * u
  let r := (1 - tau) / 2
  let C := 2 / cyclicB p tau
  have hjet := cyclic_tangent_identities_of_jet hp ell ht hcost hslope
  change ((2 - ell) * powerGradient p (-d) + ell * powerGradient p a =
    2 * powerGradient p (r * C)) ∧
    ((2 - ell) * powerGradient p u + ell * powerGradient p a =
      powerGradient p C + powerGradient p (r * C)) at hjet
  have hU (i m : Fin 3) : cyclicReference p tau i m / lpNorm p (cyclicReference p tau i) =
      (if i = m then -d else u) := by
    rw [hn i]
    unfold cyclicReference cyclicReferenceInputLength
    by_cases him : i = m
    · simp only [ite_eq_left him]
      dsimp only [d, u]
      field_simp [hc.ne', ha.ne']
    · simp only [ite_eq_right him]
      dsimp only [u]
      field_simp [hc.ne', ha.ne']
  have hB (i m : Fin 3) : stationarityPair (cyclicReference p tau) i m /
      lpNorm p (stationarityPair (cyclicReference p tau) i) =
      (if i = m then C else r * C) := by
    rw [hP i, reference_pair_shape]
    unfold cyclicReferencePairLength
    by_cases him : i = m
    · simp only [ite_eq_left him]
      dsimp only [C]
      field_simp [hc.ne', hb.ne']
    · simp only [ite_eq_right him]
      dsimp only [r, C]
      field_simp [hc.ne', hb.ne']
  intro i m
  rw [hU i m, hB (projectionNext i) m, hB (projectionPrev i) m, hT, htotal]
  simp only [div_one]
  fin_cases i <;> fin_cases m <;> simp only [projectionNext, projectionPrev]
  all_goals first
    | simpa [a, two_mul, add_comm] using hjet.1
    | simpa [a, add_comm] using hjet.2

theorem inv_cyclicConstant_le_of_cost_zero {p tau : ℝ} (hp : 2 < p) {ell : ℝ}
    (hell : 0 < ell) (ht : tau ∈ Icc (1 / 2 : ℝ) 2)
    (hcost : cyclicCostPerInput p ell tau = 0) :
    1 / cyclicConstant p ≤ ell := by
  have hp1 : 1 < p := by linarith
  have ht0 : 0 ≤ tau := by linarith [ht.1]
  have hK : 0 < cyclicConstant p := zero_lt_one.trans_le (one_le_cyclicConstant hp1)
  have hd := cyclic_denominator_pos hp1 ht0
  have hrel : ell * (3 * cyclicA p tau - (3 : ℝ) ^ (1 / p) * (2 - tau)) =
      6 * cyclicA p tau - 3 * cyclicB p tau := by
    unfold cyclicCostPerInput at hcost
    nlinarith only [hcost]
  have hratio : ell * cyclicRatio p tau = 1 := by
    unfold cyclicRatio
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2), ← mul_div_assoc]
    apply (div_eq_iff hd.ne').2
    simpa only [one_mul] using hrel
  have h := mul_le_mul_of_nonneg_left (cyclicRatio_le_constant hp1 ht) hell.le
  rw [hratio] at h
  exact (div_le_iff₀ hK).2 h

end HlawkaSchatten.AboveExponent
