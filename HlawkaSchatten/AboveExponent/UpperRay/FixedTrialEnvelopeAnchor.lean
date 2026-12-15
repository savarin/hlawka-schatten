/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.UpperRay.FixedTrialFactorIdentities

/-! # Exact payment of the fixed-trial envelope at seventeen fourths

These are the original rational power fences. The envelope, rather than
the smaller actual cyclic reciprocal, is bounded at the initial exponent.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
open HlawkaSchatten.DiagonalConstruction

theorem base_mul_envelope {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    base p * envelope p = (6 * cyclicA p (73 / 100 : ℝ) - 6) /
      (3 * cyclicA p (73 / 100 : ℝ) - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hL := size_pos p
  have hB := base_pos hp0
  have hFirst : 1 - (2 : ℝ) ^ (-(1 / p)) ≠ 0 := by
    apply ne_of_gt
    unfold base at hB
    linarith only [hB]
  have hSecond := (second_denominator_pos hp).ne'
  have hD : 3 * cyclicA p (73 / 100 : ℝ) -
      (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / p) ≠ 0 := by
    have he : cyclicA p (73 / 100 : ℝ) *
        (3 - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / p) / cyclicA p (73 / 100 : ℝ)) =
        3 * cyclicA p (73 / 100 : ℝ) - (127 / 100 : ℝ) * (3 : ℝ) ^ (1 / p) := by
      field_simp [hL.ne'] <;> ring
    rw [← he]
    exact mul_ne_zero hL.ne' hSecond
  unfold base envelope firstFactor secondFactor
  field_simp [hL.ne', hFirst, hSecond, hD] <;> ring

private theorem fixed_power_fences :
    (73 / 100 : ℝ) ^ (17 / 4 : ℝ) ≤ (8202989907 / 31250000000 : ℝ) ∧
    (2 + (8202989907 / 31250000000 : ℝ)) ^ (4 / 17 : ℝ) ≤
      (605902044579 / 500000000000 : ℝ) ∧
    (3 : ℝ) ^ (4 / 17 : ℝ) ≤ (1294982276683 / 1000000000000 : ℝ) ∧
    (1 / 2 : ℝ) ^ (4 / 17 : ℝ) ≤ (424755897109 / 500000000000 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh := (Checks.RationalPower.natRat_rpow_le_iff
      (a:=73) (b:=100) (c:=8202989907) (d:=31250000000) (m:=17) (n:=4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! hh using 1 <;> norm_num
  · have hh := (Checks.RationalPower.natRat_rpow_le_iff
      (a:=70702989907) (b:=31250000000) (c:=605902044579) (d:=500000000000)
      (m:=4) (n:=17) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! hh using 1 <;> norm_num
  · have hh := (Checks.RationalPower.natRat_rpow_le_iff
      (a:=3) (b:=1) (c:=1294982276683) (d:=1000000000000) (m:=4) (n:=17)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! hh using 1 <;> norm_num
  · have hh := (Checks.RationalPower.natRat_rpow_le_iff
      (a:=1) (b:=2) (c:=424755897109) (d:=500000000000) (m:=4) (n:=17)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    convert! hh using 1 <;> norm_num

private theorem fixed_size_bounds :
    cyclicA (17 / 4 : ℝ) (73 / 100 : ℝ) ≤ (605902044579 / 500000000000 : ℝ) ∧
    (3 : ℝ) ^ (4 / 17 : ℝ) ≤ (1294982276683 / 1000000000000 : ℝ) ∧
    (2 : ℝ) ^ (-(4 / 17 : ℝ)) ≤ (424755897109 / 500000000000 : ℝ) := by
  obtain ⟨ht, hL, hR, hH⟩ := fixed_power_fences
  have hp : (1 / (17 / 4 : ℝ)) = (4 / 17 : ℝ) := by norm_num
  have ha := Real.rpow_le_rpow
    (show (0 : ℝ) ≤ (73 / 100 : ℝ) ^ (17 / 4 : ℝ) + 2 by positivity)
    (show (73 / 100 : ℝ) ^ (17 / 4 : ℝ) + 2 ≤
      2 + (8202989907 / 31250000000 : ℝ) by linarith only [ht])
    (by norm_num : (0 : ℝ) ≤ 4 / 17)
  refine ⟨?_, hR, ?_⟩
  · simpa only [cyclicA, hp] using ha.trans hL
  · simpa only [Real.rpow_neg_eq_inv_rpow,
      show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num] using hH

theorem anchor_absolute_bound : base (17 / 4 : ℝ) * envelope (17 / 4 : ℝ) ≤
    (127082453494800 / 199078477608659 : ℝ) := by
  obtain ⟨hL, hR, _hH⟩ := fixed_size_bounds
  have hA := size_ge_one (by norm_num : (0 : ℝ) < 17 / 4)
  have hc : (127 / 100 : ℝ) * (3 : ℝ) ^ (4 / 17 : ℝ) ≤
      (164462749138741 / 100000000000000 : ℝ) := by linarith only [hR]
  have hd : 0 < 3 * cyclicA (17 / 4 : ℝ) (73 / 100 : ℝ) -
      (127 / 100 : ℝ) * (3 : ℝ) ^ (4 / 17 : ℝ) := by linarith only [hA, hc]
  rw [base_mul_envelope (le_refl (17 / 4 : ℝ))]
  norm_num only [show (1 / (17 / 4 : ℝ)) = (4 / 17 : ℝ) by norm_num]
  apply (div_le_iff₀ hd).mpr
  linarith only [hL, hc]

theorem anchor_absolute_lt : base (17 / 4 : ℝ) * envelope (17 / 4 : ℝ) < (639 / 1000 : ℝ) :=
  anchor_absolute_bound.trans_lt (by norm_num)

theorem anchor_envelope_lt : envelope (17 / 4 : ℝ) < (2121 / 1000 : ℝ) := by
  have hB := base_pos (by norm_num : (0 : ℝ) < 17 / 4)
  have hE : envelope (17 / 4 : ℝ) ≤ (127082453494800 / 199078477608659 : ℝ) /
      base (17 / 4 : ℝ) := by
    apply (le_div_iff₀ hB).mpr
    simpa only [mul_comm] using anchor_absolute_bound
  have hH := fixed_size_bounds.2.2
  have hBmin : (75244102891 / 250000000000 : ℝ) ≤ base (17 / 4 : ℝ) := by
    unfold base
    norm_num only [show (1 / (17 / 4 : ℝ)) = (4 / 17 : ℝ) by norm_num]
    linarith only [hH]
  calc
    _ ≤ (127082453494800 / 199078477608659 : ℝ) / base (17 / 4 : ℝ) := hE
    _ ≤ (127082453494800 / 199078477608659 : ℝ) /
        (75244102891 / 250000000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hBmin
    _ < (2121 / 1000 : ℝ) := by norm_num

end HlawkaSchatten.AboveExponent.UpperRay.FixedTrial
