/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.EntryActualThetaGeometry
public import HlawkaSchatten.AboveExponent.UpperRay.ActualPrincipalPairBound
/-! # Reusable actual Q5 negative-entry raw balance and exact equation7 budget -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem entry_actual_negative_raw_balance {p : ℝ} (X : SharpTriple p) (m i k : Fin 3)
    (him : i ≠ m) (hkm : k ≠ m) (hik : i ≠ k) :
    (-X.pairUnit i m) * lpNorm p (stationarityPair X.inputs i) +
      X.inputUnit k m * lpNorm p (X.inputs k) = lpNorm p (X.inputs m) * (-X.inputUnit m m) := by
  have hp := separation_input_pair_identity X i m
  have ht := entry_actual_total_partition X m i k him hkm hik
  nlinarith only [hp, ht]

/-- The actual all-row equation7, with the SAME selected three member norms and positive pair length. -/
theorem entry_actual_negative_power_budget {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (m i k : Fin 3) (him : i ≠ m) (hkm : k ≠ m) (hik : i ≠ k) :
    (1 / lpNorm p (stationarityPair X.inputs i)) ^ (p - 1) ≤
      (2 - sharpReciprocal p) / (lpNorm p (X.inputs m) + lpNorm p (X.inputs k)) ^ (p - 1) +
        1 / (1 + lpNorm p (X.inputs i)) ^ (p - 1) := by
  have h := actual_upper_ray_pair_inverse_bound hp X i
  have hs := entry_actual_three_sum (fun j => lpNorm p (X.inputs j)) m i k him hkm hik
  rw [hs] at h
  have he : lpNorm p (X.inputs m) + lpNorm p (X.inputs i) + lpNorm p (X.inputs k) -
      lpNorm p (X.inputs i) = lpNorm p (X.inputs m) + lpNorm p (X.inputs k) := by ring
  rw [he] at h
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (X.pair_pos i).le, Real.one_rpow]
  exact h

end HlawkaSchatten.AboveExponent.UpperRay
