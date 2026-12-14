/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.CornerPowerTools

/-!
# Original two-short-column length and angular algebra

Both representations of the same actual two pair lengths are
retained. The mixed diagonal is dropped only with its actual negative sign.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original pair-sum lower and actual ratio caps give the long-length deficit bound. -/
theorem corner_short_missing_length {a b m u v Z z Q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hu : u ≤ 1) (hv : v ≤ 1)
    (hZ : Z ≤ Q) (hz : z ≤ Q)
    (hpair : 1 + a ≤ a * u + m * Z + a * v + b * z) :
    1 - a ≤ (b + m) * Q := by
  have h1 := mul_le_mul_of_nonneg_left hu ha
  have h2 := mul_le_mul_of_nonneg_left hv ha
  have h3 := mul_le_mul_of_nonneg_left hZ hm
  have h4 := mul_le_mul_of_nonneg_left hz hb
  nlinarith only [h1, h2, h3, h4, hpair]

/-- In the mixed case the same pair sum forces the cross-column diagonal comparison. -/
theorem corner_mixed_other_diagonal {a m u Z W h : ℝ}
    (ha : 0 ≤ a) (hm : 0 < m) (hu : u ≤ 1) (hW : W ≤ 1)
    (hpair : 1 + a ≤ a * u + m * Z + W - m * h) : h ≤ Z := by
  have h1 := mul_le_mul_of_nonneg_left hu ha
  apply (mul_le_mul_iff_right₀ hm).mp
  nlinarith only [h1, hW, hpair]

/-- Both original short-column angular budgets pay the exact signed numerator estimate. -/
theorem corner_short_angular_numerator (isT : Bool) {s a b m u v V W X Z z h Q k : ℝ}
    (hs : 1 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hh : 0 ≤ h)
    (hpair1 : 1 + a ≤ a * u + m * Z + a * v + b * z)
    (hpair2 : 1 + a ≤ V + b * X + W + (if isT then -1 else 1) * m * h)
    (hangular1 : k * V ^ s + u ^ s + X ^ s + Z ^ s = 1 + k)
    (hangular2 : k * W ^ s + v ^ s + z ^ s + (if isT then -1 else 1) * h ^ s = 1 + k)
    (hbudget : Q ^ s = X ^ s + Z ^ s + z ^ s + (if isT then -1 else 1) * h ^ s) :
    a * Q ^ s ≤ s * (if isT then b * (X + z) + m * Z else b * (X + z) + m * (Z + h)) := by
  have hs0 : 0 ≤ s := (zero_lt_one.trans hs).le
  have hdu := corner_rpow_deficit hs.le hu
  have hdv := corner_rpow_deficit hs.le hv
  have hdV := corner_rpow_deficit hs.le hV
  have hdW := corner_rpow_deficit hs.le hW
  have hweighted := mul_le_mul_of_nonneg_left (add_le_add hdV hdW) hk.1
  have hraw : Q ^ s ≤ s * ((2 - u - v) + k * (2 - V - W)) := by
    nlinarith only [hdu, hdv, hweighted, hangular1, hangular2, hbudget]
  have hfirst : a * (2 - u - v) ≤ m * Z + b * z - (1 - a) := by
    nlinarith only [hpair1]
  have hsecond : 2 - V - W ≤ 1 - a + b * X + (if isT then -1 else 1) * m * h := by
    linarith only [hpair2]
  have hak0 : 0 ≤ a * k := mul_nonneg ha.1 hk.1
  have hak1 : a * k ≤ 1 := by
    have he := mul_le_mul_of_nonneg_right ha.2 hk.1
    nlinarith only [he, hk.2]
  have hweightedSecond := mul_le_mul_of_nonneg_left hsecond hak0
  have hdrop := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hak1) (sub_nonneg.mpr ha.2)
  have hnumerator : a * ((2 - u - v) + k * (2 - V - W)) ≤
      m * Z + b * z + (a * k) * (b * X + (if isT then -1 else 1) * m * h) := by
    nlinarith only [hfirst, hweightedSecond, hdrop]
  have hB : a * ((2 - u - v) + k * (2 - V - W)) ≤
      (if isT then b * (X + z) + m * Z else b * (X + z) + m * (Z + h)) := by
    cases isT
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hnumerator ⊢
      have hlinear := mul_le_mul_of_nonneg_right hak1
        (add_nonneg (mul_nonneg hb hX) (mul_nonneg hm hh))
      nlinarith only [hnumerator, hlinear]
    · simp only [↓reduceIte, neg_one_mul] at hnumerator ⊢
      have hlinear := mul_le_mul_of_nonneg_right hak1 (mul_nonneg hb hX)
      have hnegative := mul_nonneg hak0 (mul_nonneg hm hh)
      nlinarith only [hnumerator, hlinear, hnegative]
  calc
    a * Q ^ s ≤ a * (s * ((2 - u - v) + k * (2 - V - W))) :=
      mul_le_mul_of_nonneg_left hraw ha.1
    _ = s * (a * ((2 - u - v) + k * (2 - V - W))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB hs0

end HlawkaSchatten.AboveExponent
