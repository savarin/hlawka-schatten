/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.PlaneHlawka
public import HlawkaSchatten.AboveExponent.Reduction.SharpData

/-!
# An attaining sharp triple has no zero coordinate column

Deleting a zero column preserves all seven norms. Two-coordinate Hlawka
then contradicts the sharp cost equality, since the reciprocal is below one.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private def dropCoordinate (m : Fin 3) (v : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun j => v (m.succAbove j)

private theorem drop_add (m : Fin 3) (v w : Fin 3 → ℝ) :
    dropCoordinate m (v + w) = dropCoordinate m v + dropCoordinate m w := rfl

private theorem norm_drop {p : ℝ} (hp : 0 < p) (m : Fin 3) (v : Fin 3 → ℝ)
    (hv : v m = 0) : lpNorm p (dropCoordinate m v) = lpNorm p v := by
  unfold DiagonalConstruction.lpNorm dropCoordinate
  congr 1
  rw [Fin.sum_univ_succAbove (fun i : Fin 3 => ‖v i‖ ^ p) m, hv, norm_zero,
    Real.zero_rpow hp.ne', zero_add]

private theorem zero_column_hlawka {p : ℝ} (hp : 2 < p) (m : Fin 3)
    (a b c : Fin 3 → ℝ) (ha : a m = 0) (hb : b m = 0) (hc : c m = 0) :
    pairSizeSum (lpNorm p) a b c ≤
      inputSizeSum (lpNorm p) a b c + lpNorm p (a + b + c) := by
  have hp0 : 0 < p := by linarith
  have h := hlawka_finTwo hp (dropCoordinate m a) (dropCoordinate m b) (dropCoordinate m c)
  simp only [pairSizeSum, inputSizeSum, ← drop_add] at h
  rw [norm_drop hp0 m (a + b) (by simp [ha, hb]),
    norm_drop hp0 m (a + c) (by simp [ha, hc]),
    norm_drop hp0 m (b + c) (by simp [hb, hc]),
    norm_drop hp0 m a ha, norm_drop hp0 m b hb, norm_drop hp0 m c hc,
    norm_drop hp0 m (a + b + c) (by simp [ha, hb, hc])] at h
  exact h

theorem SharpTriple.column_nonzero {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (m : Fin 3) : ∃ i : Fin 3, X.inputs i m ≠ 0 := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  by_contra h
  push_neg at h
  have hplane := zero_column_hlawka hp2 m (X.inputs 0) (X.inputs 1) (X.inputs 2)
    (h 0) (h 1) (h 2)
  have ht : lpNorm p (X.inputs 0 + X.inputs 1 + X.inputs 2) = 1 := by
    simpa only [stationarityTotal, Fin.sum_univ_three] using X.total_one
  rw [ht] at hplane
  have heq := X.cost_eq
  rw [X.total_one] at heq
  have hpos : 0 < (1 - sharpReciprocal p) *
      (inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1) :=
    mul_pos (sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2)
      (sub_pos.mpr X.input_sum_gt_one)
  nlinarith only [hplane, heq, hpos]

end HlawkaSchatten.AboveExponent
