/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerData
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.LogBridge

/-! Exact scalar logarithm anchors, including inversion and every power-of-two reduction. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open scoped BigOperators

theorem cast_rationalValue (cs : List ℚ) (x : ℚ) :
    (rationalValue cs x : ℝ) = analysisValue cs (x : ℝ) := by
  induction cs with
  | nil => simp [rationalValue, analysisValue]
  | cons q qs ih =>
      simp only [rationalValue, analysisValue, Rat.cast_add, Rat.cast_mul, ih]

theorem cast_thirteenLogSeries (q : ℚ) :
    (thirteenLogSeries q : ℝ) =
      2 * ∑ k ∈ Finset.range 13, (q : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
  change (Rat.castHom ℝ) (2 * ∑ k ∈ Finset.range 13,
    q ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℚ)) = _
  rw [map_mul, map_sum]
  simp only [eq_ratCast, Rat.cast_ofNat, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]

theorem cast_thirteenLogRemainder (q : ℚ) :
    (thirteenLogRemainder q : ℝ) =
      2 * (q : ℝ) ^ 27 / (27 * (1 - (q : ℝ) ^ 2)) := by
  simp only [thirteenLogRemainder, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_one]

private theorem point_log_bounds {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (thirteenLogSeries q : ℝ) ≤ Real.log ((1 + (q : ℝ)) / (1 - (q : ℝ))) ∧
      Real.log ((1 + (q : ℝ)) / (1 - (q : ℝ))) ≤
        ((thirteenLogSeries q + thirteenLogRemainder q : ℚ) : ℝ) := by
  have h := log_atanh_thirteen_bounds
    (show (0 : ℝ) ≤ (q : ℝ) from (Rat.cast_nonneg (K := ℝ)).mpr hq0)
    (show (q : ℝ) < 1 from by
      simpa only [Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hq1)
  simpa only [cast_thirteenLogSeries, Rat.cast_add, cast_thirteenLogRemainder,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using h

private theorem log_two_bounds :
    (thirteenLogSeries (1 / 3) : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ ((thirteenLogSeries (1 / 3) + thirteenLogRemainder (1 / 3) : ℚ) : ℝ) := by
  have h := point_log_bounds (q := 1 / 3) (by norm_num) (by norm_num)
  have heq : (1 + ((1 / 3 : ℚ) : ℝ)) / (1 - ((1 / 3 : ℚ) : ℝ)) = 2 := by norm_num
  rw [heq] at h
  exact h

namespace LogAnchorData

private theorem ratio_range (d : LogAnchorData) (h : d.Checks) :
    0 ≤ d.ratio ∧ d.ratio < 1 := by
  have hden : 0 < d.reduced + 1 := by linarith only [h.reduced_lower]
  constructor
  · exact div_nonneg (sub_nonneg.mpr h.reduced_lower) hden.le
  · apply (div_lt_one hden).mpr
    linarith

private theorem ratio_identity (d : LogAnchorData) (h : d.Checks) :
    (1 + (d.ratio : ℝ)) / (1 - (d.ratio : ℝ)) = (d.reduced : ℝ) := by
  have hden : d.reduced + 1 ≠ 0 := by linarith only [h.reduced_lower]
  have heq : (1 + d.ratio) / (1 - d.ratio) = d.reduced := by
    dsimp only [ratio]
    field_simp [hden]
    <;> ring
  have hcast := congrArg (fun q : ℚ => (q : ℝ)) heq
  simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one] using hcast

private theorem log_argument_eq (d : LogAnchorData) (h : d.Checks) :
    Real.log (d.argument : ℝ) =
      if d.inverted then -((d.twos : ℝ) * Real.log 2 + Real.log (d.reduced : ℝ))
      else (d.twos : ℝ) * Real.log 2 + Real.log (d.reduced : ℝ) := by
  have ha : (0 : ℝ) < (d.argument : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr h.argument_pos
  have hp : (2 : ℝ) ^ d.twos ≠ 0 := pow_ne_zero _ (by norm_num)
  cases hinv : d.inverted
  · have hc : (d.reduced : ℝ) = (d.argument : ℝ) / (2 : ℝ) ^ d.twos := by
      simp [reduced, hinv]
    have he : Real.log (d.reduced : ℝ) =
        Real.log (d.argument : ℝ) - (d.twos : ℝ) * Real.log 2 := by
      rw [hc, Real.log_div ha.ne' hp, Real.log_pow]
    simp only [hinv, Bool.false_eq_true, if_false]
    linarith only [he]
  · have hc : (d.reduced : ℝ) = (1 / (d.argument : ℝ)) / (2 : ℝ) ^ d.twos := by
      simp [reduced, hinv]
    have he : Real.log (d.reduced : ℝ) =
        -Real.log (d.argument : ℝ) - (d.twos : ℝ) * Real.log 2 := by
      rw [hc, Real.log_div (one_div_ne_zero ha.ne') hp, Real.log_pow,
        one_div, Real.log_inv]
    simp only [hinv, if_true]
    linarith only [he]

/-- Every numerical premise is a finite rational field of the anchor certificate. -/
theorem log_bounds (d : LogAnchorData) (h : d.Checks) :
    (d.lower : ℝ) ≤ Real.log (d.argument : ℝ) ∧
      Real.log (d.argument : ℝ) ≤ (d.upper : ℝ) := by
  have hq := ratio_range d h
  have hy := point_log_bounds hq.1 hq.2
  rw [ratio_identity d h] at hy
  have hk : (0 : ℝ) ≤ (d.twos : ℝ) := Nat.cast_nonneg _
  have hlo := add_le_add (mul_le_mul_of_nonneg_left log_two_bounds.1 hk) hy.1
  have hhi := add_le_add (mul_le_mul_of_nonneg_left log_two_bounds.2 hk) hy.2
  have hraw : (d.rawBounds.1 : ℝ) ≤ Real.log (d.argument : ℝ) ∧
      Real.log (d.argument : ℝ) ≤ (d.rawBounds.2 : ℝ) := by
    rw [log_argument_eq d h]
    cases hinv : d.inverted
    · simpa only [rawBounds, hinv, Bool.false_eq_true, if_false, Rat.cast_add,
        Rat.cast_mul, Rat.cast_natCast, add_assoc] using And.intro hlo hhi
    · simpa only [rawBounds, hinv, if_true, Rat.cast_neg, Rat.cast_add,
        Rat.cast_mul, Rat.cast_natCast, add_assoc] using
        And.intro (neg_le_neg hhi) (neg_le_neg hlo)
  have hloPaid : (d.lower : ℝ) ≤ (d.rawBounds.1 : ℝ) :=
    (Rat.cast_le (K := ℝ)).mpr h.lower_paid
  have hhiPaid : (d.rawBounds.2 : ℝ) ≤ (d.upper : ℝ) :=
    (Rat.cast_le (K := ℝ)).mpr h.upper_paid
  exact ⟨hloPaid.trans hraw.1, hraw.2.trans hhiPaid⟩

end LogAnchorData
end HlawkaSchatten.AboveExponent.Uniform
