/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.MainSupportLower

/-!
# Original actual sharp target for the MAIN support

The pair sum is eliminated using the SAME actual zero-cost sharp
triple, without a replacement norm profile or external target premise.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem pair_vectors {p : ℝ} (Y : SharpTriple p) (i : Fin 3) :
    stationarityPair Y.inputs i = Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by
  ext m
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  fin_cases i <;> simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

/-- The original sharp zero cost gives exactly the original actual target. -/
theorem SharpTriple.pair_sum_eq_original_target {p : ℝ} (Y : SharpTriple p) :
    (∑ i, lpNorm p (stationarityPair Y.inputs i)) =
      (2 - sharpReciprocal p) * inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) +
        sharpReciprocal p := by
  have hsum : (∑ i, lpNorm p (stationarityPair Y.inputs i)) =
      pairSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
    simp [Fin.sum_univ_three, pair_vectors, projectionNext, projectionPrev, pairSizeSum,
      add_comm, add_left_comm, add_assoc]
  have hcost := Y.cost_eq
  rw [Y.total_one, mul_one, ← hsum] at hcost
  exact hcost

/-- The original pre-projection support pays the SAME actual sharp target and all original bonuses. -/
theorem SharpTriple.main_t_support_ge_actual_target {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (theta : Fin 3 → ℝ) (e : Fin 4 → ℝ) (u : ℝ)
    (he : ∀ j, 0 ≤ e j) (hu : 0 ≤ u)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2) :
    (2 - sharpReciprocal p) * inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) +
      sharpReciprocal p + (∑ j, e j) + u ≤ Y.mainTActualScore theta e u := by
  rw [← Y.pair_sum_eq_original_target]
  exact Y.main_t_actual_support_lower hp theta e u he hu hw hlabel hhead hD0 hD1 hT

end HlawkaSchatten.AboveExponent
