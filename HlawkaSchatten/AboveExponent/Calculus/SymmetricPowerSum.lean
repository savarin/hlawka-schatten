/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Monotonicity of the original symmetric charge sum

Two-point convexity gives the same actual symmetric gap its base and
exponent directions. Closed zero endpoints need no differentiability.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem pair_spread {q a b u v : ℝ} (hq : 1 ≤ q) (hv : 0 ≤ v)
    (hsum : a + b = u + v) (ha : a ≤ u) (hb : b ≤ u) :
    a ^ q + b ^ q ≤ u ^ q + v ^ q := by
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
    have hca := (convexOn_rpow hq).2 hv (hv.trans hvu)
      he' ht (by linarith only [hsumt] : eta + theta = 1)
    have hcb := (convexOn_rpow hq).2 hv (hv.trans hvu) ht he' hsumt
    simp only [smul_eq_mul, heqA, heqB] at hca hcb
    have hid : eta * v ^ q + theta * u ^ q + (theta * v ^ q + eta * u ^ q) =
        u ^ q + v ^ q := by
      calc
        _ = (theta + eta) * (u ^ q + v ^ q) := by ring
        _ = _ := by rw [hsumt, one_mul]
    exact hid ▸ add_le_add hca hcb

/-- Increasing the original reciprocal parameter toward1 decreases its symmetric charge sum. -/
theorem symmetric_power_sum_antitone {q lo hi : ℝ} (hq : 1 ≤ q)
    (hlo : lo ∈ Set.Icc (0 : ℝ) 1) (hhi : hi ∈ Set.Icc lo 1) :
    (2 - hi) ^ q + hi ^ q ≤ (2 - lo) ^ q + lo ^ q := by
  exact pair_spread hq hlo.1 (by ring) (by linarith only [hhi.1])
    (by linarith only [hhi.2, hlo.2])

/-- The original symmetric charge sum increases with its exponent on the whole rangeq>=r>=1. -/
theorem symmetric_power_sum_mono_exponent {r q x : ℝ} (hr : 1 ≤ r) (hrq : r ≤ q)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (2 - x) ^ r + x ^ r ≤ (2 - x) ^ q + x ^ q := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have ha : 0 ≤ 2 - x := by linarith only [hx.2]
  let M := ((2 - x) ^ r + x ^ r) / 2
  have hfirst := (convexOn_rpow hr).2 ha hx.1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hfirst
  rw [show (1 / 2 : ℝ) * (2 - x) + (1 / 2) * x = 1 by ring, Real.one_rpow] at hfirst
  have hM : 1 ≤ M := by dsimp only [M]; nlinarith only [hfirst]
  have hratio : 1 ≤ q / r := (one_le_div hr0).mpr hrq
  have hsecond := (convexOn_rpow hratio).2 (Real.rpow_nonneg ha r) (Real.rpow_nonneg hx.1 r)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsecond
  rw [show (1 / 2 : ℝ) * (2 - x) ^ r + (1 / 2) * x ^ r = M by dsimp only [M]; ring,
    ← Real.rpow_mul ha, ← Real.rpow_mul hx.1] at hsecond
  have he : r * (q / r) = q := by field_simp [hr0.ne']
  simp only [he] at hsecond
  have hinc := Real.rpow_le_rpow_of_exponent_le hM hratio
  rw [Real.rpow_one] at hinc
  dsimp only [M] at hinc hsecond
  nlinarith only [hinc, hsecond]

end HlawkaSchatten.AboveExponent
