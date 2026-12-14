/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.TColumnPhysical

/-!
# The original actual positive-column ratio domains

The total and every input are bounded by the same actual T head.
The T diagonal is the least input and is below the total ratio.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem pair_entries {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    stationarityPair Y.inputs i m =
      Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m := by
  have ht : stationarityTotal Y.inputs m = ∑ r, Y.inputs r m := by
    simp only [stationarityTotal, Finset.sum_apply]
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  rw [ht]
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem grad_pos (p x : ℝ) (hx : 0 < x) : powerGradient p x = x ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]

/-- Every input at a T column is at most its original actual selected pair head. -/
theorem SharpTriple.t_column_inputs_le_head {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn i m) (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) (j : Fin 3) :
    Y.inputUnit j m ≤ Y.pairUnit i m := by
  let s := p - 1
  let ell := sharpReciprocal p
  let A := 2 - ell
  let W := stationarityTotal Y.inputs m
  let d := Y.pairUnit i m
  have hs : 0 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hA : 0 < A := by dsimp only [A, ell]; linarith only [hl.2]
  have hd : 0 < d := hw.trans hhead
  have hU (r : Fin 3) : 0 < Y.inputUnit r m := div_pos (hT.1 r) (Y.input_pos r)
  have hB (r : Fin 3) : 0 < Y.pairUnit r m := by
    unfold SharpTriple.pairUnit
    rw [pair_entries]
    exact div_pos (add_pos (hT.1 _) (hT.1 _)) (Y.pair_pos r)
  have hmax (r : Fin 3) : Y.pairUnit r m ^ s ≤ d ^ s :=
    Real.rpow_le_rpow (hB r).le (hT.2 r) hs.le
  have hnonlabel (r : Fin 3) (hr : r ≠ i) : Y.pairUnit r m ^ s ≤ W ^ s :=
    Real.rpow_le_rpow (hB r).le (Y.t_column_nonlabel_pair_lt_total hp i r m hw hT hr).le hs.le
  have hsum : Y.pairUnit (projectionNext j) m ^ s + Y.pairUnit (projectionPrev j) m ^ s ≤
      d ^ s + W ^ s := by
    by_cases hn : projectionNext j = i
    · have hpn : projectionPrev j ≠ i := by
        intro hh
        have heq : projectionNext j = projectionPrev j := hn.trans hh.symm
        have hne : projectionNext j ≠ projectionPrev j := by fin_cases j <;> decide
        exact hne heq
      exact add_le_add (hmax _) (hnonlabel _ hpn)
    · exact (add_le_add (hnonlabel _ hn) (hmax _)).trans_eq (add_comm _ _)
  have hW := Real.rpow_le_rpow hw.le hhead.le hs.le
  have hweighted := mul_le_mul_of_nonneg_left hW (sub_pos.mpr hl.2).le
  have hsta := Y.stationarity hp j m
  change (2 - sharpReciprocal p) * powerGradient p (Y.inputUnit j m) =
    powerGradient p (Y.pairUnit (projectionNext j) m) +
      powerGradient p (Y.pairUnit (projectionPrev j) m) -
      sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) at hsta
  rw [grad_pos p _ (hU j), grad_pos p _ (hB _), grad_pos p _ (hB _), grad_pos p _ hw] at hsta
  have hpower : A * Y.inputUnit j m ^ s ≤ A * d ^ s := by
    dsimp only [A, ell, s, W, d] at *
    nlinarith only [hsta, hsum, hweighted]
  have hpow : Y.inputUnit j m ^ s ≤ d ^ s := by
    apply (mul_le_mul_iff_right₀ hA).mp
    convert! hpower using 1 <;> ring
  exact (Real.rpow_le_rpow_iff (hU j).le hd.le hs).mp hpow

/-- The least T input is strictly below the actual total, using the same own lengths. -/
theorem SharpTriple.t_column_least_input_lt_total {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m) :
    Y.inputUnit i m < stationarityTotal Y.inputs m := by
  let S := ∑ j, lpNorm p (Y.inputs j)
  have hS : 1 < S := by
    simpa only [S, Fin.sum_univ_three, inputSizeSum] using Y.input_sum_gt_one
  have hu : 0 < Y.inputUnit i m := div_pos (hT.1 i) (Y.input_pos i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (Y.t_column_input_order hp i m hT j) (Y.input_pos j).le
  have htotal : (∑ j, lpNorm p (Y.inputs j) * Y.inputUnit j m) = stationarityTotal Y.inputs m := by
    have he (j : Fin 3) : lpNorm p (Y.inputs j) * Y.inputUnit j m = Y.inputs j m := by
      unfold SharpTriple.inputUnit
      rw [mul_div_cancel₀ _ (Y.input_pos j).ne']
    simp only [he, stationarityTotal, Finset.sum_apply]
  have hscaled : S * Y.inputUnit i m ≤ stationarityTotal Y.inputs m := by
    change (∑ j, lpNorm p (Y.inputs j)) * Y.inputUnit i m ≤ stationarityTotal Y.inputs m
    rw [Finset.sum_mul, ← htotal]
    exact hsum
  have hstrict := mul_pos (sub_pos.mpr hS) hu
  nlinarith only [hscaled, hstrict]

/-- All original T ratios have their exact closed domains and least-diagonal relations. -/
theorem SharpTriple.t_column_ratio_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn i m) (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) :
    let d := Y.pairUnit i m
    stationarityTotal Y.inputs m / d ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ j, Y.inputUnit j m / d ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ j, Y.inputUnit i m / d ≤ Y.inputUnit j m / d) ∧
      Y.inputUnit i m / d < stationarityTotal Y.inputs m / d := by
  have hd : 0 < Y.pairUnit i m := hw.trans hhead
  refine ⟨⟨div_pos hw hd, (div_lt_one hd).mpr hhead⟩, ?_, ?_, ?_⟩
  · intro j
    exact ⟨div_pos (div_pos (hT.1 j) (Y.input_pos j)) hd,
      (div_le_one hd).mpr (Y.t_column_inputs_le_head hp i m hw hT hhead j)⟩
  · intro j
    exact (div_le_div_iff_of_pos_right hd).mpr (Y.t_column_input_order hp i m hT j)
  · exact (div_lt_div_iff_of_pos_right hd).mpr (Y.t_column_least_input_lt_total hp i m hT)

end HlawkaSchatten.AboveExponent
