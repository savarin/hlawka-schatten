/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Geometry.ActualFloorNormalization
public import HlawkaSchatten.AboveExponent.Geometry.MainPeakCap
public import HlawkaSchatten.AboveExponent.Comparison.PairChart
public import HlawkaSchatten.AboveExponent.Comparison.CyclicCoordinates

/-! # Every finite-range sharp triple has the actual endpoint input bounds

The angular cap is the norm of the two off-diagonal coordinates of a
unit pair. It supplies the chart guard, without bounding pair lengths.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem pairOffNorm_cyclicCoordinates_eq_two (p : ℝ) (i : Fin 3) (v : Fin 3 → ℝ) :
    pairOffNorm p (cyclicCoordinates i v) =
      lpNorm p (![v (projectionNext i), v (projectionPrev i)] : Fin 2 → ℝ) := by
  simp [pairOffNorm, cyclicCoordinates, lpNorm, Fin.sum_univ_two, Real.norm_eq_abs]

theorem SharpTriple.actual_pairOffNorm_lt_cap68 {p : ℝ}
    (hp : criticalExponent < p) (hpTop : p ≤ 17 / 4) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hD : ∀ m, Y.IsDColumn m m)
    (i : Fin 3) :
    pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair Y.inputs i m / lpNorm p (stationarityPair Y.inputs i))) <
      (17 / 25 : ℝ) := by
  simpa only [pairOffNorm_cyclicCoordinates_eq_two, SharpTriple.pairUnit] using
    Y.pair_off_diagonal_norm_lt_cap68 hp hpTop hw hD i

theorem SharpTriple.exists_finite_physical_normalization {p : ℝ}
    (hp : criticalExponent < p) (hpTop : p ≤ 17 / 4) (X : SharpTriple p) :
    ∃ Y : SharpTriple p,
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) =
        lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ i, (19 / 50 : ℝ) ≤ lpNorm p (Y.inputs i)) ∧
      (∀ i, Y.inputs i i ≤ 0) ∧
      (∀ i m, m ≠ i → 0 ≤ Y.inputs i m) ∧
      (∀ m, 0 ≤ stationarityTotal Y.inputs m) ∧
      (∀ i, 0 < stationarityPair Y.inputs i i) ∧
      ∀ i, pairOffNorm p (cyclicCoordinates i
        (fun m => stationarityPair Y.inputs i m / lpNorm p (stationarityPair Y.inputs i))) ≤
        (17 / 25 : ℝ) := by
  obtain ⟨Y, hn, hb, hw, hD, hdiag, hoff, hhead⟩ :=
    X.exists_all_d_normalization hp hpTop
  refine ⟨Y, hn, hb, ?_, hdiag, hoff, (fun m => (hw m).le), hhead, ?_⟩
  · intro i
    rw [hn i]
    exact (X.own_norm_gt_floor38 hp hpTop i).le
  · intro i
    exact (Y.actual_pairOffNorm_lt_cap68 hp hpTop hw hD i).le

end HlawkaSchatten.AboveExponent
