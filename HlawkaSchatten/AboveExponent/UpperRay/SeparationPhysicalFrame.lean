/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOffInput
/-! # Original Q4 separation and all physical entry bounds in one actual compatible frame -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- All original Q4 conditions refer to this SAME actual signed coordinate image and its own norms. -/
theorem separation_exists_physical_frame {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (X : SharpTriple p) :
    ∃ (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (Y : SharpTriple p),
      (∀ m, sgn m = 1 ∨ sgn m = -1) ∧
      (∀ i m, Y.inputs i m = sgn m * X.inputs i (e m)) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ m, stationarityTotal Y.inputs m = sgn m * stationarityTotal X.inputs (e m)) ∧
      (∀ m, 0 < stationarityTotal Y.inputs m) ∧
      (∀ m, Y.HasColumnLabel m m) ∧
      (∀ m, (3 : ℝ) ^ (-(1 / p)) ≤ Y.pairUnit m m) ∧
      (∀ i m, i ≠ m → |Y.pairUnit i m| < (69 / 100 : ℝ)) ∧
      (∀ m, (133 / 200 : ℝ) < (Y.pairUnit m m) ^ (p - 1)) ∧
      (∀ i m, i ≠ m → (29 / 100 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) < Y.inputUnit i m) ∧
      ∀ i m, i ≠ m → (29 / 100 : ℝ) < Y.inputUnit i m := by
  obtain ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, hl, hh, hoff⟩ := separation_exists_head_frame hp X
  have hpow (m : Fin 3) : (133 / 200 : ℝ) < (Y.pairUnit m m) ^ (p - 1) := by
    have hm : 0 < Y.pairUnit m m :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).trans_le (hh m)
    exact separation_actual_head_power hp Y m hm (fun j hj => (hoff m j (Ne.symm hj)).le)
  have hin (i m : Fin 3) (him : i ≠ m) := separation_actual_off_input hp Y hw hh hoff i m him
  exact ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, hl, hh, hoff, hpow,
    (fun i m him => (hin i m him).1), (fun i m him => (hin i m him).2)⟩

end HlawkaSchatten.AboveExponent.UpperRay
