/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.DColumnPhysical

/-!
# Actual positive-column equations and least input

Every denominator and row length comes from the same actual sharp
triple. The sign of the diagonal term is the original T-column sign.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem grad_pos (p x : ℝ) (hx : 0 < x) : powerGradient p x = x ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]

private theorem stationarity_sum {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (j m : Fin 3) :
    (2 - sharpReciprocal p) * powerGradient p (Y.inputUnit j m) +
      powerGradient p (Y.pairUnit j m) +
      sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) =
        ∑ r, powerGradient p (Y.pairUnit r m) := by
  have hh := Y.stationarity hp j m
  change (2 - sharpReciprocal p) * powerGradient p (Y.inputUnit j m) =
    powerGradient p (Y.pairUnit (projectionNext j) m) +
      powerGradient p (Y.pairUnit (projectionPrev j) m) -
      sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) at hh
  rw [sum_cyclic (fun r => powerGradient p (Y.pairUnit r m)) j]
  linear_combination hh

/-- The T label selects the least actual normalized input in its positive column. -/
theorem SharpTriple.t_column_input_order {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m) (j : Fin 3) :
    Y.inputUnit i m ≤ Y.inputUnit j m := by
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent, hp]
  have hA : 0 < 2 - sharpReciprocal p := by
    linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have hmono : StrictMono (powerGradient p) := by
    intro x y hxy
    rw [powerGradient_eq_signedPower, powerGradient_eq_signedPower]
    exact strictMono_signedPower (sub_pos.mpr hp1) hxy
  have hi := stationarity_sum hp Y i m
  have hj := stationarity_sum hp Y j m
  have hpair := hmono.monotone (hT.2 j)
  apply hmono.le_iff_le.mp
  by_contra hn
  have hprod := mul_pos hA (sub_pos.mpr (lt_of_not_ge hn))
  nlinarith only [hi, hj, hpair, hprod]

/-- The actual positive-column angular budget has its required negative diagonal contribution. -/
theorem SharpTriple.t_column_angular_budget {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn i m) (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) :
    sharpReciprocal p * (stationarityTotal Y.inputs m / Y.pairUnit i m) ^ (p - 1) +
      (2 - sharpReciprocal p) *
        ((∑ j, (Y.inputUnit j m / Y.pairUnit i m) ^ (p - 1)) -
          2 * (Y.inputUnit i m / Y.pairUnit i m) ^ (p - 1)) = 2 := by
  have hd : 0 < Y.pairUnit i m := hw.trans hhead
  have hU (j : Fin 3) : 0 < Y.inputUnit j m := div_pos (hT.1 j) (Y.input_pos j)
  have hlin : (2 - sharpReciprocal p) *
      ((∑ j, powerGradient p (Y.inputUnit j m)) - 2 * powerGradient p (Y.inputUnit i m)) +
      sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) =
      2 * powerGradient p (Y.pairUnit i m) := by
    have h0 := stationarity_sum hp Y 0 m
    have h1 := stationarity_sum hp Y 1 m
    have h2 := stationarity_sum hp Y 2 m
    have hi := stationarity_sum hp Y i m
    simp only [Fin.sum_univ_three] at h0 h1 h2 hi ⊢
    nlinarith only [h0, h1, h2, hi]
  simp only [grad_pos p _ (hU _), grad_pos p _ hw, grad_pos p _ hd] at hlin
  have hden : 0 < Y.pairUnit i m ^ (p - 1) := Real.rpow_pos_of_pos hd _
  rw [Real.div_rpow hw.le hd.le]
  simp_rw [Real.div_rpow (hU _).le hd.le]
  rw [← Finset.sum_div]
  convert! congrArg (fun v : ℝ => v / Y.pairUnit i m ^ (p - 1)) hlin using 1 <;>
    field_simp [hden.ne'] <;> ring

/-- Both pair-length expressions at a T column use the actual negative diagonal sign. -/
theorem SharpTriple.t_column_length_equations {p : ℝ} (Y : SharpTriple p)
    (i m : Fin 3) (hT : Y.IsTColumn i m) (hd : 0 < Y.pairUnit i m) :
    lpNorm p (stationarityPair Y.inputs i) =
      stationarityTotal Y.inputs m / Y.pairUnit i m -
        lpNorm p (Y.inputs i) * (Y.inputUnit i m / Y.pairUnit i m) ∧
    lpNorm p (stationarityPair Y.inputs i) =
      lpNorm p (Y.inputs (projectionNext i)) * (Y.inputUnit (projectionNext i) m / Y.pairUnit i m) +
      lpNorm p (Y.inputs (projectionPrev i)) * (Y.inputUnit (projectionPrev i) m / Y.pairUnit i m) := by
  have hunit (j : Fin 3) : lpNorm p (Y.inputs j) * Y.inputUnit j m = Y.inputs j m := by
    unfold SharpTriple.inputUnit
    rw [mul_div_cancel₀ _ (Y.input_pos j).ne']
  have hpair : Y.pairUnit i m * lpNorm p (stationarityPair Y.inputs i) =
      stationarityTotal Y.inputs m - Y.inputs i m := by
    unfold SharpTriple.pairUnit
    rw [div_mul_cancel₀ _ (Y.pair_pos i).ne']
    rfl
  have htotal : stationarityTotal Y.inputs m =
      Y.inputs i m + Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m := by
    simpa only [stationarityTotal, Finset.sum_apply] using sum_cyclic (fun j => Y.inputs j m) i
  constructor
  · have hu := hunit i
    field_simp [hd.ne']
    nlinarith only [hpair, hu]
  · have hn := hunit (projectionNext i)
    have hp := hunit (projectionPrev i)
    field_simp [hd.ne']
    nlinarith only [hpair, hn, hp, htotal]

end HlawkaSchatten.AboveExponent
