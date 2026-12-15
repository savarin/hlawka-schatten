/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.EntryActualNegativeBound
public import HlawkaSchatten.AboveExponent.UpperRay.EntryInitialPowerActual
public import HlawkaSchatten.AboveExponent.UpperRay.EntryActualTheta
public import HlawkaSchatten.AboveExponent.UpperRay.NegativeEntryFirstBound
/-! # Original Q5 initial actual .54 negative-entry bound -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem entry_actual_initial_negative_of_frame {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (hw : ∀ m, 0 < stationarityTotal X.inputs m)
    (hhead : ∀ m, (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit m m)
    (hoff : ∀ i m, i ≠ m → |X.pairUnit i m| < (69 / 100 : ℝ))
    (i m : Fin 3) (him : i ≠ m) : -(27 / 50 : ℝ) ≤ X.pairUnit i m := by
  by_cases hneg : X.pairUnit i m < 0
  · have hlo (j n : Fin 3) (hjn : j ≠ n) : (29 / 100 : ℝ) ≤ X.inputUnit j n :=
      (separation_actual_off_input hp X hw hhead hoff j n hjn).2.le
    have hup (j n : Fin 3) (hjn : j ≠ n) := entry_initial_actual_input_upper hp X hw hhead hoff j n hjn
    have ht (n : Fin 3) := entry_actual_theta_of_frame hp X hw hhead hoff n
    have h := entry_actual_negative_bound hp X (by norm_num : (0 : ℝ) ≤ 29 / 100)
      (by norm_num : (0 : ℝ) ≤ 1087 / 1000) ht hlo hup i m him hneg
    have hf := NegativeEntryFirstBound.negative_entry_bound
      (actual_upper_ray_input_gt_021 hp X m).le (X.input_le_one m)
    have hb := h.trans hf
    linarith only [hb]
  · linarith only [hneg]

/-- The SAME actual Q4 image now has the original theta, initial input coefficient and .54 pair bound. -/
theorem entry_exists_initial_frame {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (X : SharpTriple p) :
    ∃ (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (Y : SharpTriple p),
      (∀ m, sgn m = 1 ∨ sgn m = -1) ∧
      (∀ i m, Y.inputs i m = sgn m * X.inputs i (e m)) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ m, stationarityTotal Y.inputs m = sgn m * stationarityTotal X.inputs (e m)) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧ (∀ m, Y.HasColumnLabel m m) ∧
      (∀ m, (3 : ℝ) ^ (-(1 / p)) ≤ Y.pairUnit m m) ∧
      (∀ i m, i ≠ m → |Y.pairUnit i m| < (69 / 100 : ℝ)) ∧
      (∀ m, (133 / 200 : ℝ) < (Y.pairUnit m m) ^ (p - 1)) ∧
      (∀ i m, i ≠ m → (29 / 100 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) < Y.inputUnit i m) ∧
      (∀ i m, i ≠ m → (29 / 100 : ℝ) < Y.inputUnit i m) ∧
      (∀ m, -Y.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal Y.inputs m) ∧
      (∀ i m, i ≠ m → Y.inputUnit i m ≤
        (1087 / 1000 : ℝ) / (2 - sharpReciprocal p) ^ (1 / (p - 1))) ∧
      ∀ i m, i ≠ m → -(27 / 50 : ℝ) ≤ Y.pairUnit i m := by
  obtain ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, hl, hh, hoff, hc, huH, hu, ht⟩ :=
    entry_exists_theta_frame hp X
  have hupper (i m : Fin 3) (him : i ≠ m) := entry_initial_actual_input_upper hp Y hw hh hoff i m him
  have hnegative (i m : Fin 3) (him : i ≠ m) := entry_actual_initial_negative_of_frame hp Y hw hh hoff i m him
  exact ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, hl, hh, hoff, hc, huH, hu, ht, hupper, hnegative⟩

end HlawkaSchatten.AboveExponent.UpperRay
