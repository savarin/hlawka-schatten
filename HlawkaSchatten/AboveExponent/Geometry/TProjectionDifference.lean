/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ActualUnitRows

/-!
# Original same-column T projection differences

The original stationarity equations control every projected input.
The least diagonal and all own pair entries belong to one sharp triple.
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

/-- The actual T input differences retain their own pair powers exactly. -/
theorem SharpTriple.t_column_power_difference {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) (j : Fin 3) :
    (2 - sharpReciprocal p) *
        (Y.columnAbsRatio i m j ^ (p - 1) - Y.columnAbsRatio i m i ^ (p - 1)) =
      1 - (Y.pairUnit j m / Y.pairUnit i m) ^ (p - 1) := by
  have hd : 0 < Y.pairUnit i m := hw.trans hhead
  have hu (r : Fin 3) : 0 < Y.inputUnit r m := div_pos (hT.1 r) (Y.input_pos r)
  have hb (r : Fin 3) : 0 < Y.pairUnit r m :=
    (hu i).trans_le (Y.t_column_pair_ge_least_input hp i m hT r)
  have hi := stationarity_sum hp Y i m
  have hj := stationarity_sum hp Y j m
  rw [grad_pos p _ (hu i), grad_pos p _ (hb i)] at hi
  rw [grad_pos p _ (hu j), grad_pos p _ (hb j)] at hj
  have hh : (2 - sharpReciprocal p) *
      (Y.inputUnit j m ^ (p - 1) - Y.inputUnit i m ^ (p - 1)) =
        Y.pairUnit i m ^ (p - 1) - Y.pairUnit j m ^ (p - 1) := by
    linarith only [hi, hj]
  have hden : 0 < Y.pairUnit i m ^ (p - 1) := Real.rpow_pos_of_pos hd _
  simp only [SharpTriple.columnAbsRatio, abs_of_pos (hu _),
    Real.div_rpow (hu _).le hd.le, Real.div_rpow (hb _).le hd.le]
  field_simp [hden.ne']
  nlinarith only [hh]

/-- The original T projection denominator is positive, including every coordinate-axis limit. -/
theorem SharpTriple.t_column_projection_diagonal {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) :
    Y.columnAbsRatio i m i ^ (p - 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have ht := Y.t_column_ratio_domains hp i m hw hT hhead
  have hu : 0 < Y.inputUnit i m := div_pos (hT.1 i) (Y.input_pos i)
  have hx : Y.columnAbsRatio i m i ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [SharpTriple.columnAbsRatio, abs_of_pos hu]
    exact ⟨(ht.2.1 i).1, ht.2.2.2.trans ht.1.2⟩
  refine ⟨Real.rpow_pos_of_pos hx.1 _, ?_⟩
  simpa only [Real.one_rpow] using Real.rpow_lt_rpow hx.1.le hx.2 hs

end HlawkaSchatten.AboveExponent
