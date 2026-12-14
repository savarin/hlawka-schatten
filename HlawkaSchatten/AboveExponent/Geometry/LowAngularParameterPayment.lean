/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ColumnHeadCoordinates
public import HlawkaSchatten.AboveExponent.Calculus.AngularParameterChange
public import HlawkaSchatten.AboveExponent.Reduction.OriginalSmoothnessReserve

/-!
# Actual payment for the low one-sided angular change

Only the two D multipliers are capped. Their actual column budgets
and actual input-sum reserve pay exactly the changed target.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def SharpTriple.primedDExcess {p : ℝ} (Y : SharpTriple p) (ell' : ℝ) (i : Fin 3) : ℝ :=
  ell' * Y.columnTotalRatio i i ^ (p - 1) +
    (2 - ell') * (∑ j, Y.columnAbsRatio i i j ^ (p - 1)) - 2

/-- Each actual D column has exactly its original capped share of the primed angular correction. -/
theorem SharpTriple.main_d_parameter_excess_bound {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) (hw : 0 < stationarityTotal Y.inputs i)
    (hD : Y.IsDColumn i i) {ell' D : ℝ} (hprime : sharpReciprocal p ≤ ell')
    (hweight : D ∈ Set.Icc (0 : ℝ) (1 / (p - 1))) :
    D * Y.primedDExcess ell' i ≤ (ell' - sharpReciprocal p) *
      (2 * (1 - sharpReciprocal p) / ((p - 1) * (2 - sharpReciprocal p) * sharpReciprocal p)) := by
  let s := p - 1
  let ell := sharpReciprocal p
  let y := Y.columnTotalRatio i i ^ s
  let z := ∑ j, Y.columnAbsRatio i i j ^ s
  have hs : 0 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hell := sharpReciprocal_pos_and_lt_one hp
  have hraw := Y.d_column_angular_budget hp i i hw hD
  have hbudget : ell * y + (2 - ell) * z = 2 + (2 - ell) * (0 : ℝ) := by
    simpa only [ell, y, z, s, SharpTriple.columnTotalRatio, SharpTriple.columnAbsRatio,
    mul_zero, add_zero] using hraw
  have hyraw := (Y.d_column_charged_ratios_lt_one hp i i hw hD).1
  have hy : y ≤ 1 / ell := by
    apply (le_div_iff₀ hell.1).mpr
    change ell * y < 1 at hyraw
    nlinarith only [hyraw]
  have hh := angular_parameter_excess_capped hs hell hprime hy hweight hbudget
  simpa only [SharpTriple.primedDExcess, mul_zero, add_zero] using hh

/-- Both actual D corrections are paid by the original low input-sum reserve at the SAME sharp triple. -/
theorem SharpTriple.low_two_d_parameter_excess_bound {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw0 : 0 < stationarityTotal Y.inputs 0) (hw1 : 0 < stationarityTotal Y.inputs 1)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) {ell' D0 D1 : ℝ}
    (hprime : sharpReciprocal p ≤ ell')
    (hweight0 : D0 ∈ Set.Icc (0 : ℝ) (1 / (p - 1)))
    (hweight1 : D1 ∈ Set.Icc (0 : ℝ) (1 / (p - 1))) :
    D0 * Y.primedDExcess ell' 0 + D1 * Y.primedDExcess ell' 1 ≤
      (ell' - sharpReciprocal p) *
        (inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) - 1) := by
  have h0 := Y.main_d_parameter_excess_bound hp 0 hw0 hD0 hprime hweight0
  have h1 := Y.main_d_parameter_excess_bound hp 1 hw1 hD1 hprime hweight1
  have hres := Y.low_one_sided_parameter_reserve hp hp3
  have hpaid := mul_le_mul_of_nonneg_left hres (sub_nonneg.mpr hprime)
  simp only [div_eq_mul_inv] at h0 h1 hpaid ⊢
  nlinarith only [h0, h1, hpaid]

end HlawkaSchatten.AboveExponent
