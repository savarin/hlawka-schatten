/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
/-! # Reciprocal two-power norms transport the original coefficient-root bound -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

private theorem positive_root_div_power {s A Y : ℝ}
    (hs : 0 < s) (hA : 0 < A) (hY : 0 < Y) :
    (A^(1/s)/Y)^s=A/Y^s := by
  rw [Real.div_rpow (Real.rpow_nonneg hA.le _) hY.le,
    ←Real.rpow_mul hA.le,one_div_mul_cancel hs.ne',Real.rpow_one]

/-- Unnormalized power-norm monotonicity retains both original terms and their exact own denominators. -/
theorem reciprocal_two_power_lower {r s A B Y Z : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hA : 0 < A) (hB : 0 < B) (hY : 0 < Y) (hZ : 0 < Z)
    (hcoef : A^(1/s) ≤ B^(1/r)) :
    (B/Y^r+1/Z^r)^(-(1/r)) ≤ (A/Y^s+1/Z^s)^(-(1/s)) := by
  have hs : 0 < s := hr.trans_le hrs
  let a : ℝ := A^(1/s)/Y
  let b : ℝ := 1/Z
  let c : ℝ := B^(1/r)/Y
  have ha : 0 < a := div_pos (Real.rpow_pos_of_pos hA _) hY
  have hb : 0 < b := one_div_pos.mpr hZ
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos hB _) hY
  have hac : a ≤ c := div_le_div_of_nonneg_right hcoef hY.le
  have hm := Real.rpow_add_rpow_le ha.le hb.le hr hrs
  have hsum : a^r+b^r ≤ c^r+b^r :=
    add_le_add (Real.rpow_le_rpow ha.le hac hr.le) le_rfl
  have hnext := Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _)) hsum (one_div_pos.mpr hr).le
  have hleft : a^s+b^s=A/Y^s+1/Z^s := by
    rw [positive_root_div_power hs hA hY]
    dsimp only [b]
    rw [Real.div_rpow (by norm_num : (0:ℝ)≤1) hZ.le,Real.one_rpow]
  have hright : c^r+b^r=B/Y^r+1/Z^r := by
    rw [positive_root_div_power hr hB hY]
    dsimp only [b]
    rw [Real.div_rpow (by norm_num : (0:ℝ)≤1) hZ.le,Real.one_rpow]
  have hpos : 0 < (a^s+b^s)^(1/s) :=
    Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)) _
  have hinv := one_div_le_one_div_of_le hpos (hm.trans hnext)
  rw [hleft,hright] at hinv
  have hR : 0 ≤ B/Y^r+1/Z^r := by positivity
  have hS : 0 ≤ A/Y^s+1/Z^s := by positivity
  rw [Real.rpow_neg hR (1/r),Real.rpow_neg hS (1/s)]
  simpa only [one_div] using hinv

end HlawkaSchatten.AboveExponent.UpperRay
