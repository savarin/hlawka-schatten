/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.Powers

/-!
# Closed fences for a varying nonnegative exponent

The real exponent is bounded by two fixed exponents. Their enclosures
are joined after applying the direction change at the actual base one.
The rational wrapper checks both existing root fences and exponent order.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.RationalPower

open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval

/-- The interval hull of two exact rational intervals. -/
def joined (A B : RatBounds) : RatBounds :=
  ⟨min A.lo B.lo, max A.hi B.hi⟩

/-- Endpoint enclosures contain every intervening nonnegative real power. -/
theorem contains_rpow_between {x q a b : ℝ} {A B : RatBounds}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (haq : a ≤ q) (hqb : q ≤ b)
    (hA : Contains A (x ^ a)) (hB : Contains B (x ^ b)) :
    Contains (joined A B) (x ^ q) := by
  have h := rpow_exponent_bounds hx ha haq hqb
  change ((min A.lo B.lo : ℚ) : ℝ) ≤ x ^ q ∧
    x ^ q ≤ ((max A.hi B.hi : ℚ) : ℝ)
  rw [Rat.cast_min, Rat.cast_max]
  by_cases hx1 : x ≤ 1
  · simp only [ite_eq_left hx1] at h
    exact ⟨(min_le_right _ _).trans (hB.1.trans h.1),
      (h.2.trans hA.2).trans (le_max_left _ _)⟩
  · simp only [ite_eq_right hx1] at h
    exact ⟨(min_le_left _ _).trans (hA.1.trans h.1),
      (h.2.trans hB.2).trans (le_max_right _ _)⟩

/-- Both root fences, including positive denominators, and closed exponent order. -/
def varyingFence (I : RatBounds) (m0 n0 : ℕ) (A : RatBounds)
    (m1 n1 : ℕ) (B : RatBounds) : Bool :=
  (rootFence I m0 n0 A.lo A.hi && rootFence I m1 n1 B.lo B.hi) &&
    decide ((m0 : ℚ) / (n0 : ℚ) ≤ (m1 : ℚ) / (n1 : ℚ))

/-- The same actual base satisfies both endpoint fences and the joined power bound. -/
theorem varyingFence_sound {I A B : RatBounds} {m0 n0 m1 n1 : ℕ}
    (h : varyingFence I m0 n0 A m1 n1 B = true) {x q : ℝ} (hx : Contains I x)
    (hlo : (m0 : ℝ) / (n0 : ℝ) ≤ q) (hhi : q ≤ (m1 : ℝ) / (n1 : ℝ)) :
    Contains (joined A B) (x ^ q) := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hf, _horder⟩
  rcases Bool.and_eq_true_iff.mp hf with ⟨h0, h1⟩
  have hg := (rootFence_eq_true I m0 n0 A.lo A.hi).mp h0
  have hbase : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hg.2.1
  have hn : (0 : ℝ) < (n0 : ℝ) := by exact_mod_cast hg.2.2.1
  have ha : 0 ≤ (m0 : ℝ) / (n0 : ℝ) := div_nonneg (Nat.cast_nonneg m0) hn.le
  exact contains_rpow_between (hbase.trans hx.1) ha hlo hhi
    (rootFence_sound h0 hx) (rootFence_sound h1 hx)

end HlawkaSchatten.AboveExponent.Checks.RationalPower
