/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.DColumnPhysical

/-!
# The original actual complementary-pair length bound

The actual sharp cost and the triangle bound on the omitted pair
give the strict bound at each input, before imposing any column signs.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem pair_vectors {p : ℝ} (Y : SharpTriple p) (i : Fin 3) :
    stationarityPair Y.inputs i = Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by
  ext m
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  simp only [stationarityTotal, Finset.sum_apply]
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

/-- Every original actual complementary pair sum strictly exceeds one plus the omitted input length. -/
theorem SharpTriple.one_add_input_lt_complementary_pairs {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) :
    1 + lpNorm p (Y.inputs i) <
      lpNorm p (stationarityPair Y.inputs (projectionNext i)) +
        lpNorm p (stationarityPair Y.inputs (projectionPrev i)) := by
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent, hp]
  have htriangle : lpNorm p (stationarityPair Y.inputs i) ≤
      lpNorm p (Y.inputs (projectionNext i)) + lpNorm p (Y.inputs (projectionPrev i)) := by
    rw [pair_vectors]
    exact lpNorm_add hp1.le _ _
  have hpairSum : (∑ j, lpNorm p (stationarityPair Y.inputs j)) =
      pairSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
    simp [Fin.sum_univ_three, pair_vectors, projectionNext, projectionPrev, pairSizeSum,
      add_comm, add_left_comm, add_assoc]
  have hnSum : (∑ j, lpNorm p (Y.inputs j)) =
      inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
    simp only [Fin.sum_univ_three, inputSizeSum]
  have hstrict := mul_pos (sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2)
    (sub_pos.mpr Y.input_sum_gt_one)
  have hcost := Y.cost_eq
  rw [Y.total_one, mul_one] at hcost
  have hglobal : 1 + (∑ j, lpNorm p (Y.inputs j)) < ∑ j, lpNorm p (stationarityPair Y.inputs j) := by
    rw [hpairSum, hnSum]
    nlinarith only [hcost, hstrict]
  rw [sum_cyclic (fun j => lpNorm p (Y.inputs j)) i,
    sum_cyclic (fun j => lpNorm p (stationarityPair Y.inputs j)) i] at hglobal
  linarith only [hglobal, htriangle]

end HlawkaSchatten.AboveExponent
