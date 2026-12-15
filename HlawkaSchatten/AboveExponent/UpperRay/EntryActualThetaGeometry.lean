/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationPhysicalFrame
/-! # Actual original Q5 stationarity and selection of a negative pair -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem entry_actual_gradient_monotone {p : ℝ} (hp : 1 < p) : Monotone (powerGradient p) := by
  intro x y hxy
  rw [powerGradient_eq_signedPower, powerGradient_eq_signedPower]
  exact (strictMono_signedPower (sub_pos.mpr hp)).monotone hxy

theorem entry_actual_gradient_pos {p x : ℝ} (hx : 0 < x) : powerGradient p x = x ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]

theorem entry_actual_gradient_neg {p x : ℝ} (hx : x < 0) : powerGradient p x = -(-x) ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one,
    neg_mul, one_mul, abs_of_neg hx]

theorem entry_actual_stationarity_all {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (i m : Fin 3) :
    (2 - sharpReciprocal p) * powerGradient p (X.inputUnit i m) =
      (∑ j, powerGradient p (X.pairUnit j m)) - powerGradient p (X.pairUnit i m) -
        sharpReciprocal p * powerGradient p (stationarityTotal X.inputs m) := by
  have h := X.stationarity (upper_ray_above_critical hp) i m
  have he : (∑ j, powerGradient p (X.pairUnit j m)) = powerGradient p (X.pairUnit i m) +
      powerGradient p (X.pairUnit (projectionNext i) m) +
        powerGradient p (X.pairUnit (projectionPrev i) m) := by
    fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
  change (2 - sharpReciprocal p) * powerGradient p (X.inputUnit i m) =
    powerGradient p (X.pairUnit (projectionNext i) m) +
      powerGradient p (X.pairUnit (projectionPrev i) m) -
        sharpReciprocal p * powerGradient p (stationarityTotal X.inputs m) at h
  rw [he]
  linarith only [h]

theorem entry_actual_three_sum (f : Fin 3 → ℝ) (m i k : Fin 3)
    (him : i ≠ m) (hkm : k ≠ m) (hik : i ≠ k) : (∑ j, f j) = f m + f i + f k := by
  fin_cases m <;> fin_cases i <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> ring

theorem entry_actual_input_normalization {p : ℝ} (X : SharpTriple p) (i m : Fin 3) :
    lpNorm p (X.inputs i) * X.inputUnit i m = X.inputs i m := by
  unfold SharpTriple.inputUnit
  rw [mul_div_cancel₀ _ (X.input_pos i).ne']

theorem entry_actual_total_partition {p : ℝ} (X : SharpTriple p) (m i k : Fin 3)
    (him : i ≠ m) (hkm : k ≠ m) (hik : i ≠ k) :
    stationarityTotal X.inputs m = lpNorm p (X.inputs m) * X.inputUnit m m +
      lpNorm p (X.inputs i) * X.inputUnit i m + lpNorm p (X.inputs k) * X.inputUnit k m := by
  rw [entry_actual_input_normalization, entry_actual_input_normalization, entry_actual_input_normalization]
  change (∑ j, X.inputs j m) = _
  exact entry_actual_three_sum (fun j => X.inputs j m) m i k him hkm hik

theorem entry_actual_theta_diagonal {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (m : Fin 3) (hw : 0 < stationarityTotal X.inputs m)
    (hcounter : (119 / 100 : ℝ) * stationarityTotal X.inputs m < -X.inputUnit m m) :
    (2 - sharpReciprocal p) * (-X.inputUnit m m) ^ (p - 1) =
      sharpReciprocal p * (stationarityTotal X.inputs m) ^ (p - 1) -
        powerGradient p (X.pairUnit (projectionNext m) m) -
          powerGradient p (X.pairUnit (projectionPrev m) m) := by
  have hneg : X.inputUnit m m < 0 := by linarith only [hw, hcounter]
  have h := X.stationarity (upper_ray_above_critical hp) m m
  change (2 - sharpReciprocal p) * powerGradient p (X.inputUnit m m) =
    powerGradient p (X.pairUnit (projectionNext m) m) +
      powerGradient p (X.pairUnit (projectionPrev m) m) -
        sharpReciprocal p * powerGradient p (stationarityTotal X.inputs m) at h
  rw [entry_actual_gradient_neg hneg, entry_actual_gradient_pos hw] at h
  linarith only [h]

theorem entry_actual_theta_negative_pair {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (m : Fin 3) (hw : 0 < stationarityTotal X.inputs m)
    (hcounter : (119 / 100 : ℝ) * stationarityTotal X.inputs m < -X.inputUnit m m) :
    ∃ i k : Fin 3, i ≠ m ∧ k ≠ m ∧ i ≠ k ∧ X.pairUnit i m < 0 ∧
      X.pairUnit i m ≤ X.pairUnit k m := by
  have hp1 : 1 < p := by linarith only [hp]
  have hd : 0 < -X.inputUnit m m := by linarith only [hcounter, hw]
  have hdiag := entry_actual_theta_diagonal hp X m hw hcounter
  have hpar := sharp_upper_ray_reciprocal hp
  have hell : sharpReciprocal p ≤ (639 / 1000 : ℝ) := hpar.2.1.trans hpar.2.2.1.le
  have hmin : min (X.pairUnit (projectionNext m) m) (X.pairUnit (projectionPrev m) m) < 0 := by
    by_contra hn
    have hN : 0 ≤ X.pairUnit (projectionNext m) m :=
      (le_of_not_gt hn).trans (min_le_left _ _)
    have hP : 0 ≤ X.pairUnit (projectionPrev m) m :=
      (le_of_not_gt hn).trans (min_le_right _ _)
    have hgN := entry_actual_gradient_monotone hp1 hN
    have hgP := entry_actual_gradient_monotone hp1 hP
    rw [powerGradient_zero] at hgN hgP
    have hwd : stationarityTotal X.inputs m ≤ -X.inputUnit m m := by
      linarith only [hcounter, hw]
    have hwp := Real.rpow_le_rpow hw.le hwd (sub_nonneg.mpr hp1.le)
    have hm := mul_le_mul_of_nonneg_left hwp hpar.1.le
    have hpos := mul_pos (show 0 < 2 - 2 * sharpReciprocal p by linarith only [hell])
      (Real.rpow_pos_of_pos hd (p - 1))
    nlinarith only [hdiag, hgN, hgP, hm, hpos]
  by_cases horder : X.pairUnit (projectionNext m) m ≤ X.pairUnit (projectionPrev m) m
  · refine ⟨projectionNext m, projectionPrev m, ?_, ?_, ?_, ?_, horder⟩
    · fin_cases m <;> decide
    · fin_cases m <;> decide
    · fin_cases m <;> decide
    · simpa only [min_eq_left horder] using hmin
  · have hrev := le_of_not_ge horder
    refine ⟨projectionPrev m, projectionNext m, ?_, ?_, ?_, ?_, hrev⟩
    · fin_cases m <;> decide
    · fin_cases m <;> decide
    · fin_cases m <;> decide
    · simpa only [min_eq_right hrev] using hmin

end HlawkaSchatten.AboveExponent.UpperRay
