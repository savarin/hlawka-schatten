/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.CornerColumnAlgebra

/-!
# Original two-short-column bound before the quantitative bootstrap

The same two actual pair-length representations and signed angular
budgets give both bootstrap inputs. The zero-Q branch is retained.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- Both original short-column branches pay the length and angular bootstrap inputs. -/
theorem corner_short_column_bounds (isT : Bool) {s a b m u v V W X Z z h Q k : ℝ}
    (hs : 1 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) (hm : 0 < m)
    (hk : k ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hh : 0 ≤ h) (hQ : 0 ≤ Q)
    (hpair1 : 1 + a ≤ a * u + m * Z + a * v + b * z)
    (hpair2 : 1 + a ≤ V + b * X + W + (if isT then -1 else 1) * m * h)
    (hcross : isT = true → 1 + a ≤ a * u + m * Z + W - m * h)
    (hT : isT = true → W ≤ 1 ∧ h ≤ z)
    (hangular1 : k * V ^ s + u ^ s + X ^ s + Z ^ s = 1 + k)
    (hangular2 : k * W ^ s + v ^ s + z ^ s + (if isT then -1 else 1) * h ^ s = 1 + k)
    (hbudget : Q ^ s = X ^ s + Z ^ s + z ^ s + (if isT then -1 else 1) * h ^ s) :
    1 - a ≤ (b + m) * Q ∧
      a * Q ^ (s - 1) ≤ (s * (2 : ℝ) ^ (1 - 1 / s)) * (b + m) := by
  let C := (2 : ℝ) ^ (1 - 1 / s)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hC : 1 ≤ C := corner_holder_coefficient_ge_one hs
  have hdata : (X ≤ Q ∧ Z ≤ Q ∧ z ≤ Q ∧ h ≤ Q) ∧
      (if isT then b * (X + z) + m * Z else b * (X + z) + m * (Z + h)) ≤ C * (b + m) * Q := by
    cases isT
    · have hbudget' : Q ^ s = X ^ s + Z ^ s + z ^ s + h ^ s := by
        simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using hbudget
      have hdomains := corner_positive_power_domains hs0 hX hZ hz hh hQ hbudget'
      have hXZ : X ^ s + z ^ s ≤ Q ^ s := by
        linarith only [hbudget', Real.rpow_nonneg hZ s, Real.rpow_nonneg hh s]
      have hZH : Z ^ s + h ^ s ≤ Q ^ s := by
        linarith only [hbudget', Real.rpow_nonneg hX s, Real.rpow_nonneg hz s]
      have hfirst := corner_two_term_holder hs hX hz hQ hXZ
      have hsecond := corner_two_term_holder hs hZ hh hQ hZH
      refine ⟨hdomains, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      convert! add_le_add (mul_le_mul_of_nonneg_left hfirst hb)
        (mul_le_mul_of_nonneg_left hsecond hm.le) using 1 <;> (try dsimp only [C]) <;> ring
    · rcases hT rfl with ⟨hW1, hhz⟩
      have hhZ := corner_mixed_other_diagonal ha.1 hm hu.2 hW1 (hcross rfl)
      have hbudget' : Q ^ s = X ^ s + Z ^ s + z ^ s - h ^ s := by
        simpa only [↓reduceIte, neg_one_mul, sub_eq_add_neg] using hbudget
      have hdomains := corner_mixed_power_domains hs0 hX hZ hz hh hQ hhZ hhz hbudget'
      have hXZ : X ^ s + z ^ s ≤ Q ^ s := by
        have hpow := Real.rpow_le_rpow hh hhZ hs0.le
        linarith only [hbudget', hpow]
      have hfirst := corner_two_term_holder hs hX hz hQ hXZ
      have hQC : Q ≤ C * Q := by
        have ht := mul_le_mul_of_nonneg_right hC hQ
        simpa only [one_mul] using ht
      have hsecond := hdomains.2.1.trans hQC
      refine ⟨hdomains, ?_⟩
      simp only [↓reduceIte]
      convert! add_le_add (mul_le_mul_of_nonneg_left hfirst hb)
        (mul_le_mul_of_nonneg_left hsecond hm.le) using 1 <;> (try dsimp only [C]) <;> ring
  refine ⟨corner_short_missing_length ha.1 hb hm.le hu.2 hv.2 hdata.1.2.1 hdata.1.2.2.1 hpair1, ?_⟩
  have hnum := corner_short_angular_numerator isT hs ha hb hm.le hk hu.1 hv.1 hV hW hX hZ hz hh
    hpair1 hpair2 hangular1 hangular2 hbudget
  have hpaid : a * Q ^ s ≤ (s * C * (b + m)) * Q := by
    have ht := hnum.trans (mul_le_mul_of_nonneg_left hdata.2 hs0.le)
    convert! ht using 1 <;> ring
  rcases eq_or_lt_of_le hQ with he | he
  · subst Q
    rw [Real.zero_rpow (sub_pos.mpr hs).ne', mul_zero]
    exact mul_nonneg (mul_nonneg hs0.le (Real.rpow_pos_of_pos (by norm_num) _).le) (add_nonneg hb hm.le)
  · have hrepr : Q ^ s = Q ^ (s - 1) * Q := by
      rw [Real.rpow_sub he, Real.rpow_one, div_mul_cancel₀ _ he.ne']
    apply (mul_le_mul_iff_left₀ he).mp
    rw [hrepr] at hpaid
    convert! hpaid using 1 <;> (try dsimp only [C]) <;> ring

end HlawkaSchatten.AboveExponent
