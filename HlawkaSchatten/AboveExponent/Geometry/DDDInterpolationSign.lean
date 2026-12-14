/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Geometry.DDDAngularBounds

/-! # The actual common-multiplier interpolation sign

The three columns use one multiplier and one actual head vector. The
positive sign follows from their exact budgets and the total-row reserve.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators

/-- The original quantitative reserve remains available before the strict threshold estimate. -/
theorem SharpTriple.ddd_total_sum_le_root_plus_one {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD : ∀ i, Y.IsDColumn i i) :
    (∑ i, Y.dddPowerRows 0 i) ≤ (3 : ℝ) ^ (1 / p) + 1 := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hd (i : Fin 3) : 0 < Y.pairUnit i i :=
    (Y.d_column_dominance hp i i (hw i) (hD i)).1
  have hc (i : Fin 3) : sharpReciprocal p * Y.dddPowerRows 0 i ≤ 1 :=
    (Y.d_column_charged_ratios_lt_one hp i i (hw i) (hD i)).1.le
  apply ddd_total_row_sum_le hp0 (sharpReciprocal_pos_and_lt_one hp).1
    (fun i => Y.pairUnit i i ^ p) (Y.dddPowerRows 0)
    (fun i => (Y.head_power_domains hp0 i (hd i)).1)
    (fun i => (Y.head_power_domains hp0 i (hd i)).2)
    (Y.ddd_head_mass hp hw hD) hc
  simpa only [lpNorm, Real.norm_eq_abs, abs_of_pos (hd _)] using
    Y.ddd_total_weighted_support hp hw hd

theorem SharpTriple.ddd_interpolation_correction_pos {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD : ∀ i, Y.IsDColumn i i) :
    0 < ∑ i, ((∑ j, Y.columnAbsRatio i i j ^ (p - 1)) -
      Y.columnTotalRatio i i ^ (p - 1)) := by
  have hell : sharpReciprocal p < 2 := by
    linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  apply ddd_common_angular_correction_pos hell
    (fun i => Y.columnTotalRatio i i ^ (p - 1))
    (fun j i => Y.columnAbsRatio i i j ^ (p - 1))
  · intro i
    exact Y.d_column_angular_budget hp i i (hw i) (hD i)
  · have hsum := Y.ddd_total_sum_lt_five_halves hp hw hD
    change (∑ i, Y.columnTotalRatio i i ^ (p - 1)) < 5 / 2 at hsum
    linarith only [hsum]

end HlawkaSchatten.AboveExponent
