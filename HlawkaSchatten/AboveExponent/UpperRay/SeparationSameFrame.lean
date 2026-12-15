/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationUnitCoordinates
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationSameTransport
/-! # Original Q4 same-sign ordered frame from the SAME actual quartet -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Every domain and normalization guard in the original same-sign scalar argument is actual. -/
theorem separation_same_ordered_frame {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69 / 100 : ℝ) ≤ X.pairUnit (projectionNext k) m)
    (hother : (69 / 100 : ℝ) ≤ X.pairUnit (projectionPrev k) m)
    (horder : X.pairUnit (projectionPrev k) m ≤ X.pairUnit (projectionNext k) m)
    (hhead : (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit (projectionNext k) m) :
    let n := lpNorm p (X.inputs k)
    let b := X.pairUnit (projectionNext k) m
    let t := X.pairUnit (projectionPrev k) m / b
    let W := stationarityTotal X.inputs m / b
    let Y := X.inputUnit k m / b
    0 < b ∧ (69 / 100 : ℝ) ≤ t ∧ t ≤ 1 ∧ 0 ≤ W ∧ 0 ≤ Y ∧
      W ≤ min (t / (69 / 100 : ℝ)) (1 + (37 / 125 : ℝ) * ((17 / 4 : ℝ) / p)) ∧
      sharpReciprocal p * W ^ (p - 1) + (2 - sharpReciprocal p) * Y ^ (p - 1) = 1 + t ^ (p - 1) ∧
      lpNorm p (stationarityPair X.inputs (projectionNext k)) +
        t * lpNorm p (stationarityPair X.inputs (projectionPrev k)) = W + n * Y := by
  let n := lpNorm p (X.inputs k)
  let b := X.pairUnit (projectionNext k) m
  let c := X.pairUnit (projectionPrev k) m
  let t := c / b
  let W := stationarityTotal X.inputs m / b
  let Y := X.inputUnit k m / b
  have hb : 0 < b := by dsimp only [b]; linarith only [hplus]
  have hc : 0 < c := by dsimp only [c]; linarith only [hother]
  have hb1 : b ≤ 1 := (le_abs_self b).trans (separation_pair_unit_abs_le_one hp X (projectionNext k) m)
  have hs := separation_same_heavy_inputs hp X k m hplus hother
  have hw : stationarityTotal X.inputs m ≤ 1 := (le_abs_self _).trans (separation_total_abs_le_one hp X m)
  have hu : 0 < X.inputUnit k m := div_pos hs.2.1 (X.input_pos k)
  have ht0 : (69 / 100 : ℝ) ≤ t := by
    apply (le_div_iff₀ hb).mpr
    dsimp only [c] at *
    nlinarith only [hb1, hother]
  have ht1 : t ≤ 1 := (div_le_one hb).mpr horder
  have hW : 0 ≤ W := div_nonneg hs.1.le hb.le
  have hY : 0 ≤ Y := div_nonneg hu.le hb.le
  have hC0 : W ≤ t / (69 / 100 : ℝ) := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 69 / 100)).mpr
    have hnum : (69 / 100 : ℝ) * stationarityTotal X.inputs m ≤ c := by
      dsimp only [c]
      nlinarith only [hw, hother]
    have hdiv := div_le_div_of_nonneg_right hnum hb.le
    convert! hdiv using 1 <;> dsimp only [W, t] <;> ring
  have hC1 : W ≤ 1 + (37 / 125 : ℝ) * ((17 / 4 : ℝ) / p) := by
    have ha : 0 < (3 : ℝ) ^ (-(1 / p)) := Real.rpow_pos_of_pos (by norm_num) _
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) ha hhead
    have hwdiv := div_le_div_of_nonneg_right hw hb.le
    have he : 1 / ((3 : ℝ) ^ (-(1 / p))) = (3 : ℝ) ^ (1 / p) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), one_div, inv_inv]
    rw [he] at hdiv
    exact (hwdiv.trans hdiv).trans (separation_three_root_chord hp)
  have hpow := separation_same_power_identity hp X k m hplus hother
  have hbp : 0 < b ^ (p - 1) := Real.rpow_pos_of_pos hb _
  have hbudget : sharpReciprocal p * W ^ (p - 1) + (2 - sharpReciprocal p) * Y ^ (p - 1) =
      1 + t ^ (p - 1) := by
    change sharpReciprocal p * (stationarityTotal X.inputs m / b) ^ (p - 1) +
      (2 - sharpReciprocal p) * (X.inputUnit k m / b) ^ (p - 1) = 1 + (c / b) ^ (p - 1)
    rw [Real.div_rpow hs.1.le hb.le, Real.div_rpow hu.le hb.le, Real.div_rpow hc.le hb.le]
    change sharpReciprocal p * (stationarityTotal X.inputs m) ^ (p - 1) +
      (2 - sharpReciprocal p) * (X.inputUnit k m) ^ (p - 1) = b ^ (p - 1) + c ^ (p - 1) at hpow
    field_simp [hbp.ne']
    nlinarith only [hpow]
  have hi : lpNorm p (stationarityPair X.inputs (projectionNext k)) * b =
      stationarityTotal X.inputs m - X.inputs (projectionNext k) m := by
    dsimp only [b]
    unfold SharpTriple.pairUnit
    rw [mul_div_cancel₀ _ (X.pair_pos _).ne']
    rfl
  have hj : lpNorm p (stationarityPair X.inputs (projectionPrev k)) * c =
      stationarityTotal X.inputs m - X.inputs (projectionPrev k) m := by
    dsimp only [c]
    unfold SharpTriple.pairUnit
    rw [mul_div_cancel₀ _ (X.pair_pos _).ne']
    rfl
  have hn : n * X.inputUnit k m = X.inputs k m := by
    dsimp only [n]
    unfold SharpTriple.inputUnit
    rw [mul_div_cancel₀ _ (X.input_pos k).ne']
  have htotal : stationarityTotal X.inputs m = X.inputs k m +
      X.inputs (projectionNext k) m + X.inputs (projectionPrev k) m := by
    fin_cases k <;> simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
  have hraw : lpNorm p (stationarityPair X.inputs (projectionNext k)) * b +
      lpNorm p (stationarityPair X.inputs (projectionPrev k)) * c =
        stationarityTotal X.inputs m + n * X.inputUnit k m := by
    linarith only [hi, hj, hn, htotal]
  have hobj : lpNorm p (stationarityPair X.inputs (projectionNext k)) +
      t * lpNorm p (stationarityPair X.inputs (projectionPrev k)) = W + n * Y := by
    dsimp only [t, W, Y]
    field_simp [hb.ne']
    nlinarith only [hraw]
  exact ⟨hb, ht0, ht1, hW, hY, le_min hC0 hC1, hbudget, hobj⟩

end HlawkaSchatten.AboveExponent.UpperRay
