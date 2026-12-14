/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTNormalizedCoupling
public import HlawkaSchatten.AboveExponent.Geometry.OneTResponseModel

/-!
# The coupled Holder lower bound uses the actual sharp-triple lengths

The two own-length denominators, the pair floors and the linear
normalization are discharged from the same physical positive column.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem normalized_deficit {s c P a : ℝ} (hs : 1 < s)
    (hc : 0 < c) (hP : 0 ≤ P) (ha : 0 ≤ a) :
    P ^ s / (c ^ (s / (s - 1)) + a ^ (s / (s - 1))) ^ (s - 1) =
      (P / c) ^ s / (1 + (a / c) ^ (s / (s - 1))) ^ (s - 1) := by
  let r := s / (s - 1)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hr : 0 < c ^ r := Real.rpow_pos_of_pos hc _
  have hsum : 0 < c ^ r + a ^ r := add_pos_of_pos_of_nonneg hr (Real.rpow_nonneg ha r)
  have hid : r * (s - 1) = s := by dsimp only [r]; field_simp [(sub_pos.mpr hs).ne']
  change P ^ s / (c ^ r + a ^ r) ^ (s - 1) = (P / c) ^ s / (1 + (a / c) ^ r) ^ (s - 1)
  rw [Real.div_rpow hP hc.le, Real.div_rpow ha hc.le]
  rw [show 1 + a ^ r / c ^ r = (c ^ r + a ^ r) / c ^ r by field_simp [hr.ne'],
    Real.div_rpow hsum.le hr.le, ← Real.rpow_mul hc.le, hid]
  field_simp [(Real.rpow_pos_of_pos hc s).ne', (Real.rpow_pos_of_pos hsum (s - 1)).ne']

private theorem pair_entries {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    stationarityPair Y.inputs i m =
      Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m := by
  have ht : stationarityTotal Y.inputs m = ∑ r, Y.inputs r m := by
    simp only [stationarityTotal, Finset.sum_apply]
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  rw [ht]
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

/-- Both original negative-column Holder quantities share one actual positive-column lower bound. -/
theorem SharpTriple.one_t_actual_coupled_lower {p : ℝ} (hp : criticalExponent < p)
    (hp3 : 3 ≤ p) (Y : SharpTriple p) (k : Fin 3)
    (hw : 0 < stationarityTotal Y.inputs k) (hT : Y.IsTColumn k k) :
    let s := p - 1
    let r := s / (s - 1)
    let alpha := (2 - sharpReciprocal p) ^ (1 / s)
    let eta := sharpReciprocal p ^ (1 / s)
    let c := alpha / eta
    let V := eta * stationarityTotal Y.inputs k
    let x := Y.pairUnit (projectionNext k) k / V
    let g := Y.pairUnit (projectionPrev k) k / V
    let J := fun i : Fin 3 => (alpha * lpNorm p (stationarityPair Y.inputs i)) ^ s /
      (c ^ r + lpNorm p (Y.inputs i) ^ r) ^ (s - 1)
    1 / (x ^ r + g ^ r + 1 / 2 ^ (1 / (s - 1))) ^ (s - 1) ≤
      J (projectionNext k) + J (projectionPrev k) := by
  dsimp only
  let s := p - 1
  let alpha := (2 - sharpReciprocal p) ^ (1 / s)
  let eta := sharpReciprocal p ^ (1 / s)
  let c := alpha / eta
  let V := eta * stationarityTotal Y.inputs k
  let x := Y.pairUnit (projectionNext k) k / V
  let g := Y.pairUnit (projectionPrev k) k / V
  let P := alpha * lpNorm p (stationarityPair Y.inputs (projectionNext k))
  let Q := alpha * lpNorm p (stationarityPair Y.inputs (projectionPrev k))
  let a := lpNorm p (Y.inputs (projectionNext k))
  let b := lpNorm p (Y.inputs (projectionPrev k))
  have hs : 2 ≤ s := by dsimp only [s]; linarith only [hp3]
  have hs1 : 1 < s := by linarith only [hs]
  have hl := sharpReciprocal_pos_and_lt_one hp
  have halpha : 0 < alpha := Real.rpow_pos_of_pos (by linarith only [hl.2]) _
  have heta : 0 < eta := Real.rpow_pos_of_pos hl.1 _
  have hc : 0 < c := div_pos halpha heta
  have hV : 0 < V := mul_pos heta hw
  have hP : 0 < P := mul_pos halpha (Y.pair_pos _)
  have hQ : 0 < Q := mul_pos halpha (Y.pair_pos _)
  have ha : 0 < a := Y.input_pos _
  have hb : 0 < b := Y.input_pos _
  have hpairpos (i : Fin 3) : 0 < Y.pairUnit i k := by
    unfold SharpTriple.pairUnit
    rw [pair_entries]
    exact div_pos (add_pos (hT.1 _) (hT.1 _)) (Y.pair_pos _)
  have hx : 0 ≤ x := (div_pos (hpairpos _) hV).le
  have hg : 0 ≤ g := (div_pos (hpairpos _) hV).le
  have hnext : projectionNext (projectionNext k) = projectionPrev k := by fin_cases k <;> decide
  have hprev : projectionPrev (projectionPrev k) = projectionNext k := by fin_cases k <;> decide
  have hnp : projectionNext (projectionPrev k) = k := by fin_cases k <;> decide
  have hpn : projectionPrev (projectionNext k) = k := by fin_cases k <;> decide
  have hfloor (i : Fin 3) :
      max (lpNorm p (Y.inputs (projectionNext i))) (lpNorm p (Y.inputs (projectionPrev i))) ≤
        alpha * lpNorm p (stationarityPair Y.inputs i) := by
    have hh := Y.pair_length_floor hp i
    change max (lpNorm p (Y.inputs (projectionNext i))) (lpNorm p (Y.inputs (projectionPrev i))) /
      alpha ≤ lpNorm p (stationarityPair Y.inputs i) at hh
    exact (div_le_iff₀ halpha).mp hh |>.trans_eq (mul_comm _ _)
  have haQ : a ≤ Q := by
    have hh := hfloor (projectionPrev k)
    rw [hnp, hprev] at hh
    exact (le_max_right _ _).trans hh
  have hbP : b ≤ P := by
    have hh := hfloor (projectionNext k)
    rw [hnext, hpn] at hh
    exact (le_max_left _ _).trans hh
  have hlinear : 1 ≤ (P / c) * x + (Q / c) * g := by
    have he : (P / c) * x + (Q / c) * g =
        1 + Y.inputs k k / stationarityTotal Y.inputs k := by
      dsimp only [P, Q, c, x, g, V, SharpTriple.pairUnit]
      field_simp [halpha.ne', heta.ne', hw.ne', (Y.pair_pos (projectionNext k)).ne',
        (Y.pair_pos (projectionPrev k)).ne']
      have ht : stationarityTotal Y.inputs k = ∑ i, Y.inputs i k := by
        simp only [stationarityTotal, Finset.sum_apply]
      rw [pair_entries, pair_entries, hnext, hprev, hnp, hpn, ht]
      fin_cases k <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
    rw [he]
    exact le_add_of_nonneg_right (div_nonneg (hT.1 k).le hw.le)
  have hh := oneT_normalized_two_deficits hs (div_nonneg hP.le hc.le) (div_nonneg hQ.le hc.le)
    (div_nonneg ha.le hc.le) (div_nonneg hb.le hc.le)
    ((div_le_div_iff_of_pos_right hc).mpr haQ) ((div_le_div_iff_of_pos_right hc).mpr hbP) hx hg hlinear
  rw [← normalized_deficit hs1 hc hP.le ha.le, ← normalized_deficit hs1 hc hQ.le hb.le] at hh
  exact hh

end HlawkaSchatten.AboveExponent
