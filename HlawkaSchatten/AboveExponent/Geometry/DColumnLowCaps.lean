/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.DColumnPhysical
public import HlawkaSchatten.AboveExponent.Reduction.LowReciprocalBounds

/-!
# Actual ratio caps of the original low negative-column support

The original total interval[0,2] and input interval[0,1] are derived
from the same actual pair head and the actual reciprocal lower bound.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- All original negative-column input ratios lie in the required closed unit interval. -/
theorem SharpTriple.d_column_input_ratio_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) (j : Fin 3) :
    |Y.inputUnit j m| / Y.pairUnit i m ∈ Set.Ico (0 : ℝ) 1 := by
  let x := |Y.inputUnit j m| / Y.pairUnit i m
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hd := (Y.d_column_dominance hp i m hw hD).1
  have hzero : 0 ≤ x := div_nonneg (abs_nonneg _) hd.le
  have hpzero : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hzero _
  have hraw := (Y.d_column_charged_ratios_lt_one hp i m hw hD).2 j
  have hA : 1 < 2 - sharpReciprocal p := by
    linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have hpow : x ^ (p - 1) < 1 := by nlinarith only [hraw, hA, hpzero]
  have hx : x < 1 := (Real.rpow_lt_rpow_iff hzero zero_le_one hs).mp
    (by simpa only [Real.one_rpow] using hpow)
  exact ⟨hzero, hx⟩

/-- Every actual negative-column total power is below the original low cap2. -/
theorem SharpTriple.d_column_low_total_power {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    let V := stationarityTotal Y.inputs m / Y.pairUnit i m
    0 ≤ V ^ (p - 1) ∧ V ^ (p - 1) < 2 := by
  let V := stationarityTotal Y.inputs m / Y.pairUnit i m
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hd := (Y.d_column_dominance hp i m hw hD).1
  have hV : 0 ≤ V := div_nonneg hw.le hd.le
  have hpow : 0 ≤ V ^ (p - 1) := Real.rpow_nonneg hV _
  have hraw := (Y.d_column_charged_ratios_lt_one hp i m hw hD).1
  have hhalf := (sharpReciprocal_low_caps hp hp3).2.1
  have hupper : V ^ (p - 1) < 1 / sharpReciprocal p := by
    apply (lt_div_iff₀ hl.1).mpr
    nlinarith only [hraw]
  exact ⟨hpow, hupper.trans_le hhalf⟩

/-- The original low charge ratio has the required actual bounds, with no cyclic reciprocal premise. -/
theorem sharpReciprocal_low_charge_ratio {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3) :
    (1 / 3 : ℝ) < sharpReciprocal p / (2 - sharpReciprocal p) ∧
      sharpReciprocal p / (2 - sharpReciprocal p) < 1 := by
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hh := sharpReciprocal_gt_half hp hp3
  have hA : 0 < 2 - sharpReciprocal p := by linarith only [hl.2]
  constructor
  · exact (lt_div_iff₀ hA).mpr (by nlinarith only [hh])
  · exact (div_lt_one hA).mpr (by linarith only [hl.2])

end HlawkaSchatten.AboveExponent
