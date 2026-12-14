/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.Vertex.RadicalCheck
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum

/-!
# Real soundness of elementary rational intervals

The existing rational endpoint data are reused without a new encoding.
All operations have real containment theorems. Inversion and division
require a strictly positive lower denominator endpoint.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.RationalInterval

open HlawkaSchatten.BelowExponent.Vertex

/-- Ordered rational endpoints. -/
def Valid (I : RatBounds) : Prop := I.lo ≤ I.hi

/-- The real number lies between the rational endpoints. -/
def Contains (I : RatBounds) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Closed, exact validity check. -/
def validCheck (I : RatBounds) : Bool := decide (I.lo ≤ I.hi)

@[simp] theorem validCheck_eq_true (I : RatBounds) : validCheck I = true ↔ Valid I := by
  simp [validCheck, Valid]

theorem valid_iff_cast (I : RatBounds) : Valid I ↔ (I.lo : ℝ) ≤ (I.hi : ℝ) := by
  unfold Valid
  norm_cast

theorem valid_of_contains {I : RatBounds} {x : ℝ} (hx : Contains I x) : Valid I :=
  (valid_iff_cast I).mpr (hx.1.trans hx.2)

theorem exists_contains_iff (I : RatBounds) : (∃ x : ℝ, Contains I x) ↔ Valid I := by
  constructor
  · rintro ⟨x, hx⟩
    exact valid_of_contains hx
  · intro hI
    exact ⟨(I.lo : ℝ), le_rfl, (valid_iff_cast I).mp hI⟩

theorem valid_point (q : ℚ) : Valid (RatBounds.point q) := le_rfl

theorem contains_point_iff (q : ℚ) (x : ℝ) :
    Contains (RatBounds.point q) x ↔ x = (q : ℝ) := by
  constructor
  · intro h
    exact le_antisymm h.2 h.1
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

theorem valid_add {I J : RatBounds} (hI : Valid I) (hJ : Valid J) : Valid (I.add J) :=
  add_le_add hI hJ

theorem contains_add {I J : RatBounds} {x y : ℝ} (_hI : Valid I) (_hJ : Valid J)
    (hx : Contains I x) (hy : Contains J y) : Contains (I.add J) (x + y) := by
  change ((I.lo + J.lo : ℚ) : ℝ) ≤ x + y ∧ x + y ≤ ((I.hi + J.hi : ℚ) : ℝ)
  push_cast
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem valid_sub {I J : RatBounds} (hI : Valid I) (hJ : Valid J) : Valid (I.sub J) :=
  sub_le_sub hI hJ

theorem contains_sub {I J : RatBounds} {x y : ℝ} (_hI : Valid I) (_hJ : Valid J)
    (hx : Contains I x) (hy : Contains J y) : Contains (I.sub J) (x - y) := by
  change ((I.lo - J.hi : ℚ) : ℝ) ≤ x - y ∧ x - y ≤ ((I.hi - J.lo : ℚ) : ℝ)
  push_cast
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

/-- Negation as the existing signed interval subtraction. -/
def negate (I : RatBounds) : RatBounds := (RatBounds.point 0).sub I

theorem valid_negate {I : RatBounds} (hI : Valid I) : Valid (negate I) :=
  valid_sub (valid_point 0) hI

theorem contains_negate {I : RatBounds} {x : ℝ} (hI : Valid I) (hx : Contains I x) :
    Contains (negate I) (-x) := by
  have hz : Contains (RatBounds.point 0) (0 : ℝ) :=
    ⟨by simp [RatBounds.point], by simp [RatBounds.point]⟩
  simpa only [negate, zero_sub] using contains_sub (valid_point 0) hI hz hx

private theorem constant_mul_bounds {l u y : ℝ} (hy : l ≤ y ∧ y ≤ u) (a : ℝ) :
    min (a * l) (a * u) ≤ a * y ∧ a * y ≤ max (a * l) (a * u) := by
  rcases le_total 0 a with ha | ha
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 ha),
      (mul_le_mul_of_nonneg_left hy.2 ha).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 ha),
      (mul_le_mul_of_nonpos_left hy.1 ha).trans (le_max_left _ _)⟩

private theorem rectangle_mul_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have ha := constant_mul_bounds hy a
  have hb := constant_mul_bounds hy b
  rcases le_total 0 y with hy0 | hy0
  · exact ⟨((min_le_left _ _).trans ha.1).trans (mul_le_mul_of_nonneg_right hx.1 hy0),
      ((mul_le_mul_of_nonneg_right hx.2 hy0).trans hb.2).trans (le_max_right _ _)⟩
  · exact ⟨((min_le_right _ _).trans hb.1).trans (mul_le_mul_of_nonpos_right hx.2 hy0),
      ((mul_le_mul_of_nonpos_right hx.1 hy0).trans ha.2).trans (le_max_left _ _)⟩

theorem contains_mul {I J : RatBounds} {x y : ℝ} (_hI : Valid I) (_hJ : Valid J)
    (hx : Contains I x) (hy : Contains J y) : Contains (I.mul J) (x * y) := by
  simpa only [Contains, RatBounds.mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using
    rectangle_mul_bounds hx hy

theorem valid_mul {I J : RatBounds} (hI : Valid I) (hJ : Valid J) : Valid (I.mul J) := by
  have hx : Contains I (I.lo : ℝ) := ⟨le_rfl, (valid_iff_cast I).mp hI⟩
  have hy : Contains J (J.lo : ℝ) := ⟨le_rfl, (valid_iff_cast J).mp hJ⟩
  exact valid_of_contains (contains_mul hI hJ hx hy)

/-- Reciprocal endpoints, to be used only with the strict positive guard. -/
def positiveInverse (I : RatBounds) : RatBounds := ⟨1 / I.hi, 1 / I.lo⟩

theorem valid_positiveInverse {I : RatBounds} (hI : Valid I) (hpos : 0 < I.lo) :
    Valid (positiveInverse I) :=
  one_div_le_one_div_of_le hpos hI

theorem contains_positiveInverse {I : RatBounds} {x : ℝ} (_hI : Valid I) (hpos : 0 < I.lo)
    (hx : Contains I x) : 0 < x ∧ Contains (positiveInverse I) (1 / x) := by
  have hlo : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpos
  have hxp : 0 < x := hlo.trans_le hx.1
  refine ⟨hxp, ?_, ?_⟩
  · change ((1 / I.hi : ℚ) : ℝ) ≤ 1 / x
    push_cast
    exact one_div_le_one_div_of_le hxp hx.2
  · change 1 / x ≤ ((1 / I.lo : ℚ) : ℝ)
    push_cast
    exact one_div_le_one_div_of_le hlo hx.1

/-- Division by a positive interval, with arbitrary signed numerator. -/
def positiveDivide (I J : RatBounds) : RatBounds := I.mul (positiveInverse J)

theorem valid_positiveDivide {I J : RatBounds} (hI : Valid I) (hJ : Valid J) (hpos : 0 < J.lo) :
    Valid (positiveDivide I J) := valid_mul hI (valid_positiveInverse hJ hpos)

theorem contains_positiveDivide {I J : RatBounds} {x y : ℝ}
    (hI : Valid I) (hJ : Valid J) (hpos : 0 < J.lo) (hx : Contains I x) (hy : Contains J y) :
    0 < y ∧ Contains (positiveDivide I J) (x / y) := by
  have hinv := contains_positiveInverse hJ hpos hy
  refine ⟨hinv.1, ?_⟩
  simpa only [positiveDivide, div_eq_mul_inv, one_div, one_mul, mul_one] using
    contains_mul hI (valid_positiveInverse hJ hpos) hx hinv.2

/-- Validity and a weak upper endpoint bound. -/
def upperLE (I : RatBounds) (q : ℚ) : Bool := validCheck I && decide (I.hi ≤ q)
def upperLT (I : RatBounds) (q : ℚ) : Bool := validCheck I && decide (I.hi < q)
def lowerLE (I : RatBounds) (q : ℚ) : Bool := validCheck I && decide (q ≤ I.lo)
def lowerLT (I : RatBounds) (q : ℚ) : Bool := validCheck I && decide (q < I.lo)

theorem upperLE_sound {I : RatBounds} {q : ℚ} {x : ℝ}
    (h : upperLE I q = true) (hx : Contains I x) : x ≤ (q : ℝ) := by
  have hq : I.hi ≤ q := of_decide_eq_true ((Bool.and_eq_true_iff.mp h).2)
  exact hx.2.trans (by exact_mod_cast hq)

theorem upperLT_sound {I : RatBounds} {q : ℚ} {x : ℝ}
    (h : upperLT I q = true) (hx : Contains I x) : x < (q : ℝ) := by
  have hq : I.hi < q := of_decide_eq_true ((Bool.and_eq_true_iff.mp h).2)
  exact hx.2.trans_lt (by exact_mod_cast hq)

theorem lowerLE_sound {I : RatBounds} {q : ℚ} {x : ℝ}
    (h : lowerLE I q = true) (hx : Contains I x) : (q : ℝ) ≤ x := by
  have hq : q ≤ I.lo := of_decide_eq_true ((Bool.and_eq_true_iff.mp h).2)
  exact (show (q : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast hq).trans hx.1

theorem lowerLT_sound {I : RatBounds} {q : ℚ} {x : ℝ}
    (h : lowerLT I q = true) (hx : Contains I x) : (q : ℝ) < x := by
  have hq : q < I.lo := of_decide_eq_true ((Bool.and_eq_true_iff.mp h).2)
  exact (show (q : ℝ) < (I.lo : ℝ) by exact_mod_cast hq).trans_le hx.1

/-- Two valid intervals with a strict rational gap between their endpoints. -/
def separated (I J : RatBounds) : Bool :=
  (validCheck I && validCheck J) && decide (I.hi < J.lo)

theorem separated_sound {I J : RatBounds} {x y : ℝ} (h : separated I J = true)
    (hx : Contains I x) (hy : Contains J y) : x < y := by
  have hq : I.hi < J.lo := of_decide_eq_true ((Bool.and_eq_true_iff.mp h).2)
  have hqr : (I.hi : ℝ) < (J.lo : ℝ) := by exact_mod_cast hq
  exact hx.2.trans_lt (hqr.trans_le hy.1)

end HlawkaSchatten.AboveExponent.Checks.RationalInterval
