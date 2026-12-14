/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairBase
public import HlawkaSchatten.AboveExponent.Comparison.LargePairConstants
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Complementary-coordinate bounds used by the endpoint argument -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- Concavity at one supplies the exact tangent bound on the complementary coordinate. -/
theorem largePairB_tangent {p T : ℝ} (hp : 1 ≤ p) (hT : 0 < T) (hT1 : T < 1) :
    largePairB p T ≤ 1 - T ^ p / p := by
  have hp0 : 0 < p := by linarith
  have hpow : T ^ p < 1 := Real.rpow_lt_one hT.le hT1 hp0
  have hrec : 1 / p ≤ (1 : ℝ) := (div_le_one hp0).2 hp
  have hh := rpow_one_add_le_one_add_mul_self
    (by linarith : -(1 : ℝ) ≤ -T ^ p) (one_div_nonneg.mpr hp0.le) hrec
  calc
    largePairB p T = (1 + -T ^ p) ^ (1 / p) := by simp only [largePairB, sub_eq_add_neg]
    _ ≤ 1 + (1 / p) * -T ^ p := hh
    _ = _ := by ring

/-- This lower bound on L0 is independent of the reference normalization. -/
theorem largePairL0_lower {p T c : ℝ} (hp : 1 ≤ p) (hT : 0 < T) (hT1 : T < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    c / p ≤ (1 - c * largePairB p T) / T ^ p := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hT p)).2
  have hh := mul_le_mul_of_nonneg_left (largePairB_tangent hp hT hT1) hc
  have he : c * (1 - T ^ p / p) = c - (c / p) * T ^ p := by ring
  rw [he] at hh
  linarith only [hh, hc1]

/-- On the full endpoint interval the logarithmic base drift is strictly below beta. -/
theorem largePair_base_drift_lt_beta {p T : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hT : 0 < T) (hTU : T ≤ 7 / 10) :
    T ^ p / (1 - T ^ p) < p - 2 := by
  have hp0 : 0 < p := by linarith
  have hpow0 := Real.rpow_le_rpow hT.le hTU hp0.le
  have hpow1 := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 7 / 10) (by norm_num : (7 / 10 : ℝ) ≤ 1) hp
  have hpow : T ^ p < 2 / 5 := hpow0.trans_lt (hpow1.trans_lt largePair_fixed_power_bounds.1)
  have hb : 0 < 1 - T ^ p := by linarith
  have ha : T ^ p / (1 - T ^ p) < (2 / 3 : ℝ) := by
    apply (div_lt_iff₀ hb).2
    linarith only [hpow]
  linarith only [ha, hp]

/-- The original uniform lower bound b(Q)>.96 includes the lower closed exponent endpoint. -/
theorem largePairB_at_three_tenths {p : ℝ} (hp : (27 / 10 : ℝ) ≤ p) :
    (24 / 25 : ℝ) < largePairB p (3 / 10) := by
  have hp0 : 0 < p := by linarith
  have hpow0 := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) ≤ 1) hp
  have hpow : (3 / 10 : ℝ) ^ p < 1 / 25 :=
    hpow0.trans_lt largePair_fixed_power_bounds.2.1
  have hbase : 0 < 1 - (3 / 10 : ℝ) ^ p := by linarith
  have hbase1 : 1 - (3 / 10 : ℝ) ^ p ≤ 1 :=
    sub_le_self _ (Real.rpow_nonneg (by norm_num) p)
  have hrec : 1 / p ≤ (1 : ℝ) := (div_le_one hp0).2 (by linarith)
  have hh := Real.rpow_le_rpow_of_exponent_ge hbase hbase1 hrec
  rw [Real.rpow_one] at hh
  exact lt_of_lt_of_le (by linarith only [hpow]) hh

private theorem inverse_power_tangent {u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - a * u ≤ (1 + u) ^ (-a) := by
  have hb : 0 < 1 + u := by linarith
  have hd : 0 < 1 + a * u := by nlinarith only [mul_nonneg ha hu]
  have hc := rpow_one_add_le_one_add_mul_self (by linarith : -(1 : ℝ) ≤ u) ha ha1
  have hpow : 0 < (1 + u) ^ a := Real.rpow_pos_of_pos hb a
  have hi : 1 / (1 + a * u) ≤ 1 / (1 + u) ^ a :=
    one_div_le_one_div_of_le hpow hc
  have hlo : 1 - a * u ≤ 1 / (1 + a * u) := by
    apply (le_div_iff₀ hd).2
    nlinarith only [sq_nonneg (a * u)]
  rw [Real.rpow_neg hb.le]
  simpa only [one_div] using hlo.trans hi

/-- The original two reference tangents, uniformly for every 0<=j<=p. -/
theorem largePair_reference_tangent {p r j : ℝ} (hp : 0 < p)
    (hr : 0 ≤ r) (hj : 0 ≤ j) (hjp : j ≤ p) :
    p * (1 - ((1 + 2 * r ^ p) ^ (-1 / p)) ^ j) ≤ 2 * j * r ^ p := by
  have hu : 0 ≤ 2 * r ^ p := mul_nonneg (by norm_num) (Real.rpow_nonneg hr p)
  have hb : 0 < 1 + 2 * r ^ p := by linarith
  have hh := inverse_power_tangent hu (div_nonneg hj hp.le) ((div_le_one hp).2 hjp)
  have he : -1 / p * j = -(j / p) := by ring
  rw [← he, Real.rpow_mul hb.le] at hh
  have hm := mul_le_mul_of_nonneg_left hh hp.le
  have hjprod : p * (j / p) = j := mul_div_cancel₀ _ hp.ne'
  have heq : p * (1 - j / p * (2 * r ^ p)) = p - 2 * j * r ^ p := by
    calc
      _ = p - 2 * (p * (j / p)) * r ^ p := by ring
      _ = _ := by rw [hjprod]
  rw [heq] at hm
  linarith only [hm]

end HlawkaSchatten.AboveExponent
