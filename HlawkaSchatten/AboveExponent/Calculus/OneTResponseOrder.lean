/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTResponse

/-!
# The original positive-column response increases with its exponent

This is the genuine two-pair majorization comparison; no monotonicity
of an unrelated independent power or norm expression is substituted.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem pair_power_spread {q a b u v : ℝ} (hq : 1 ≤ q)
    (hsum : a + b = u + v) (ha : a ≤ u) (hb : b ≤ u) :
    |a| ^ q + |b| ^ q ≤ |u| ^ q + |v| ^ q := by
  have hva : v ≤ a := by linarith only [hsum, hb]
  have hvu : v ≤ u := hva.trans ha
  rcases eq_or_lt_of_le hvu with he | he
  · subst v
    have hea : a = u := by linarith only [hsum, ha, hb]
    have heb : b = u := by linarith only [hsum, ha, hb]
    rw [hea, heb]
  · have hd : 0 < u - v := sub_pos.mpr he
    let theta := (a - v) / (u - v)
    let eta := (u - a) / (u - v)
    have ht : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hva) hd.le
    have he' : 0 ≤ eta := div_nonneg (sub_nonneg.mpr ha) hd.le
    have hsumt : theta + eta = 1 := by dsimp only [theta, eta]; field_simp [hd.ne']; ring
    have heqA : eta * v + theta * u = a := by dsimp only [theta, eta]; field_simp [hd.ne']; ring
    have heqB : theta * v + eta * u = b := by
      have hb' : b = u + v - a := by linarith only [hsum]
      rw [hb']
      dsimp only [theta, eta]
      field_simp [hd.ne']
      ring
    have hca := (convexOn_abs_rpow hq).2 (Set.mem_univ v) (Set.mem_univ u)
      he' ht (by linarith only [hsumt] : eta + theta = 1)
    have hcb := (convexOn_abs_rpow hq).2 (Set.mem_univ v) (Set.mem_univ u) ht he' hsumt
    simp only [smul_eq_mul, heqA, heqB] at hca hcb
    have heq : eta * |v| ^ q + theta * |u| ^ q +
        (theta * |v| ^ q + eta * |u| ^ q) = |u| ^ q + |v| ^ q := by
      calc
        _ = (theta + eta) * (|u| ^ q + |v| ^ q) := by ring
        _ = _ := by rw [hsumt, one_mul]
    exact heq ▸ add_le_add hca hcb

/-- The entire genuine scalar response is monotone in the positive exponent. -/
theorem positiveColumnResponse_mono_exponent {s u x t : ℝ} (hs : 1 < s) (hsu : s ≤ u)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxt : x ≤ t) :
    positiveColumnResponse s x t ≤ positiveColumnResponse u x t := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hu : 0 < u := hs0.trans_le hsu
  have ht0 : 0 ≤ t := hx.1.trans hxt
  let B := 1 + t ^ s - x ^ s
  let C := 1 + t ^ u - x ^ u
  have hxp : x ^ s ≤ 1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow hx.1 hx.2 hs0.le
  have hxtp := Real.rpow_le_rpow hx.1 hxt hs0.le
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith only [hxtp]
  have hBt : t ^ s ≤ B := by dsimp only [B]; linarith only [hxp]
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have hC : 0 < C := by
    have hp := Real.rpow_le_rpow hx.1 hxt hu.le
    dsimp only [C]
    linarith only [hp]
  have hsum : (1 : ℝ) + t ^ s = B + x ^ s := by dsimp only [B]; ring
  have hpower := pair_power_spread ((one_le_div hs0).mpr hsu) hsum hB1 hBt
  rw [abs_one, Real.one_rpow, abs_of_nonneg (Real.rpow_nonneg ht0 s), abs_of_pos hB,
    abs_of_nonneg (Real.rpow_nonneg hx.1 s), ← Real.rpow_mul ht0,
    ← Real.rpow_mul hx.1] at hpower
  have he : s * (u / s) = u := by field_simp [hs0.ne']
  simp only [he] at hpower
  have hmain : C ≤ B ^ (u / s) := by dsimp only [C]; linarith only [hpower]
  have hroot := Real.rpow_le_rpow hC.le hmain (one_div_pos.mpr hu).le
  rw [← Real.rpow_mul hB.le] at hroot
  have heroot : (u / s) * (1 / u) = 1 / s := by field_simp [hs0.ne', hu.ne']
  rw [heroot] at hroot
  unfold positiveColumnResponse
  exact div_le_div_of_nonneg_left ht0 (Real.rpow_pos_of_pos hC (1 / u)) hroot

end HlawkaSchatten.AboveExponent
