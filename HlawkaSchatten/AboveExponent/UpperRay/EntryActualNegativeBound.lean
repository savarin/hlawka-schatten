/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.EntryActualNegativeGeometry
public import HlawkaSchatten.AboveExponent.UpperRay.EntryNegativeBoundV2
/-! # Reusable exact equation12 for an actual negative off-entry -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- u,b are explicit actual-entry bounds; the finite/power budget and actual balances are proved here. -/
theorem entry_actual_negative_bound {p u b : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (hu : 0 ≤ u) (hb : 0 ≤ b)
    (htheta : ∀ m, -X.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal X.inputs m)
    (hlower : ∀ i m, i ≠ m → u ≤ X.inputUnit i m)
    (hupper : ∀ i m, i ≠ m → X.inputUnit i m ≤ b / (2 - sharpReciprocal p) ^ (1 / (p - 1)))
    (i m : Fin 3) (him : i ≠ m) (hneg : X.pairUnit i m < 0) :
    -X.pairUnit i m ≤
      (((119 / 100 : ℝ) * lpNorm p (X.inputs m) * b - u * (21 / 100 : ℝ)) /
        ((1 + (119 / 100 : ℝ) * lpNorm p (X.inputs m)) *
          (lpNorm p (X.inputs m) + (21 / 100 : ℝ)))) *
      (1 + (((1 + (21 / 100 : ℝ)) / 2) ^ (13 / 4 : ℝ)) /
        (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ) := by
  have hk : ∃ k : Fin 3, k ≠ m ∧ i ≠ k := by
    fin_cases i <;> fin_cases m <;> first | exact (him rfl).elim | decide
  obtain ⟨k, hkm, hik⟩ := hk
  have hnorm := mul_le_mul_of_nonneg_left (hupper i m him) (X.input_pos i).le
  have hnorm' : lpNorm p (X.inputs i) * X.inputUnit i m ≤
      lpNorm p (X.inputs i) * b / (2 - sharpReciprocal p) ^ (1 / (p - 1)) := by
    convert! hnorm using 1 <;> ring
  have hpair := separation_input_pair_identity X i m
  have hleft : lpNorm p (stationarityPair X.inputs i) * (-X.pairUnit i m) ≤
      lpNorm p (X.inputs i) * b / (2 - sharpReciprocal p) ^ (1 / (p - 1)) -
        stationarityTotal X.inputs m := by nlinarith only [hnorm', hpair]
  have hbalance := entry_actual_negative_raw_balance X m i k him hkm hik
  have hlow := mul_le_mul_of_nonneg_right (hlower k m hkm) (X.input_pos k).le
  have hdiag := mul_le_mul_of_nonneg_left (htheta m) (X.input_pos m).le
  have hright : lpNorm p (stationarityPair X.inputs i) * (-X.pairUnit i m) ≤
      (119 / 100 : ℝ) * lpNorm p (X.inputs m) * stationarityTotal X.inputs m -
        u * lpNorm p (X.inputs k) := by nlinarith only [hbalance, hlow, hdiag]
  have hA := (sharp_upper_ray_reciprocal hp).2.2.2.le
  exact entry_negative_bound (by linarith only [hp]) hA
    ⟨(actual_upper_ray_input_gt_021 hp X m).le, X.input_le_one m⟩
    ⟨(X.input_pos i).le, X.input_le_one i⟩ (actual_upper_ray_input_gt_021 hp X k).le
    hu hb (by linarith only [hneg]) (X.pair_pos i) hleft hright
    (entry_actual_negative_power_budget hp X m i k him hkm hik)

end HlawkaSchatten.AboveExponent.UpperRay
