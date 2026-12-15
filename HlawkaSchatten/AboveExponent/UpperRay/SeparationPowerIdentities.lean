/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationLengthReserve
/-! # Original Q4: the two exact actual stationarity power identities -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem cyclic_sum (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j, f j) = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem grad_pos {p x : ℝ} (hx : 0 < x) : powerGradient p x = x ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]

private theorem grad_neg {p x : ℝ} (hx : x < 0) : powerGradient p x = -(-x) ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one,
    neg_mul, one_mul, abs_of_neg hx]

/-- The same actual raw coordinate is retained on both normalized input and pair sides. -/
theorem separation_input_pair_identity {p : ℝ} (X : SharpTriple p) (i m : Fin 3) :
    lpNorm p (X.inputs i) * X.inputUnit i m +
      lpNorm p (stationarityPair X.inputs i) * X.pairUnit i m = stationarityTotal X.inputs m := by
  unfold SharpTriple.inputUnit SharpTriple.pairUnit
  rw [mul_div_cancel₀ _ (X.input_pos i).ne', mul_div_cancel₀ _ (X.pair_pos i).ne']
  change X.inputs i m + (stationarityTotal X.inputs m - X.inputs i m) = _
  ring

/-- This is an actual difference of the registered stationarity equations, with no free contact premise. -/
theorem separation_stationarity_difference {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (i j m : Fin 3) :
    (2 - sharpReciprocal p) * (powerGradient p (X.inputUnit j m) - powerGradient p (X.inputUnit i m)) =
      powerGradient p (X.pairUnit i m) - powerGradient p (X.pairUnit j m) := by
  have hi := X.stationarity (upper_ray_above_critical hp) i m
  have hj := X.stationarity (upper_ray_above_critical hp) j m
  change (2 - sharpReciprocal p) * powerGradient p (X.inputUnit i m) =
    powerGradient p (X.pairUnit (projectionNext i) m) + powerGradient p (X.pairUnit (projectionPrev i) m) -
      sharpReciprocal p * powerGradient p (stationarityTotal X.inputs m) at hi
  change (2 - sharpReciprocal p) * powerGradient p (X.inputUnit j m) =
    powerGradient p (X.pairUnit (projectionNext j) m) + powerGradient p (X.pairUnit (projectionPrev j) m) -
      sharpReciprocal p * powerGradient p (stationarityTotal X.inputs m) at hj
  have hsi := cyclic_sum (fun r => powerGradient p (X.pairUnit r m)) i
  have hsj := cyclic_sum (fun r => powerGradient p (X.pairUnit r m)) j
  nlinarith only [hi, hj, hsi, hsj]

/-- Original opposite-sign power identity, after the true heavy reserve pays both strict input signs. -/
theorem separation_opposite_power_identity {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69 / 100 : ℝ) ≤ X.pairUnit (projectionNext k) m)
    (hminus : X.pairUnit (projectionPrev k) m ≤ -(69 / 100 : ℝ)) :
    (2 - sharpReciprocal p) *
      ((-X.inputUnit (projectionNext k) m) ^ (p - 1) + (X.inputUnit (projectionPrev k) m) ^ (p - 1)) =
      (X.pairUnit (projectionNext k) m) ^ (p - 1) + (-X.pairUnit (projectionPrev k) m) ^ (p - 1) := by
  have hs := separation_opposite_heavy_inputs hp X k m hplus hminus
  have hui : X.inputUnit (projectionNext k) m < 0 := div_neg_of_neg_of_pos hs.1 (X.input_pos _)
  have huj : 0 < X.inputUnit (projectionPrev k) m := div_pos hs.2.1 (X.input_pos _)
  have hBi : 0 < X.pairUnit (projectionNext k) m := by linarith only [hplus]
  have hBj : X.pairUnit (projectionPrev k) m < 0 := by linarith only [hminus]
  have h := separation_stationarity_difference hp X (projectionNext k) (projectionPrev k) m
  rw [grad_neg hui, grad_pos huj, grad_pos hBi, grad_neg hBj] at h
  nlinarith only [h]

/-- Original same-sign power identity, retaining the actual total coordinate and remaining member. -/
theorem separation_same_power_identity {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (k m : Fin 3)
    (hplus : (69 / 100 : ℝ) ≤ X.pairUnit (projectionNext k) m)
    (hother : (69 / 100 : ℝ) ≤ X.pairUnit (projectionPrev k) m) :
    sharpReciprocal p * (stationarityTotal X.inputs m) ^ (p - 1) +
      (2 - sharpReciprocal p) * (X.inputUnit k m) ^ (p - 1) =
      (X.pairUnit (projectionNext k) m) ^ (p - 1) + (X.pairUnit (projectionPrev k) m) ^ (p - 1) := by
  have hs := separation_same_heavy_inputs hp X k m hplus hother
  have hu : 0 < X.inputUnit k m := div_pos hs.2.1 (X.input_pos k)
  have hBi : 0 < X.pairUnit (projectionNext k) m := by linarith only [hplus]
  have hBj : 0 < X.pairUnit (projectionPrev k) m := by linarith only [hother]
  have h := X.stationarity (upper_ray_above_critical hp) k m
  change (2 - sharpReciprocal p) * powerGradient p (X.inputUnit k m) =
    powerGradient p (X.pairUnit (projectionNext k) m) + powerGradient p (X.pairUnit (projectionPrev k) m) -
      sharpReciprocal p * powerGradient p (stationarityTotal X.inputs m) at h
  rw [grad_pos hu, grad_pos hBi, grad_pos hBj, grad_pos hs.1] at h
  linarith only [h]

end HlawkaSchatten.AboveExponent.UpperRay
