/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairKappaUpper
public import HlawkaSchatten.AboveExponent.Comparison.LargePairChart

/-! # The original rational endpoint guard implies the actual real slope guard -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original two rational lower constants bound the actual Q base power. -/
theorem largePair_endpoint_base_lower {e p : ℝ} (he : (27 / 10 : ℝ) ≤ e) (hep : e ≤ p) :
    (if e < 13 / 4 then (24 / 25 : ℝ) else 49 / 50) <
      largePairB p (3 / 10) ^ (p - 1) := by
  have hp : (27 / 10 : ℝ) ≤ p := he.trans hep
  have hp0 : 0 < p := by linarith only [hp]
  have hQ : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hb := largePairB_pos hp0 hQ hQ1
  have hb1 : largePairB p (3 / 10) ≤ 1 :=
    (largePairB_tangent (by linarith only [hp]) hQ hQ1).trans
      (sub_le_self _ (div_nonneg (Real.rpow_nonneg hQ.le p) hp0.le))
  have hprod : largePairB p (3 / 10) ^ (p - 1) * largePairB p (3 / 10) =
      1 - (3 / 10 : ℝ) ^ p := by
    rw [← Real.rpow_add_one hb.ne', show p - 1 + 1 = p by ring]
    exact largePairB_rpow hp0 hQ hQ1
  have hbase : 1 - (3 / 10 : ℝ) ^ p ≤ largePairB p (3 / 10) ^ (p - 1) := by
    have hh := mul_le_mul_of_nonneg_left hb1 (Real.rpow_nonneg hb.le (p - 1))
    simpa only [hprod, mul_one] using hh
  by_cases hh : e < 13 / 4
  · rw [if_pos hh]
    have hpow := (Real.rpow_le_rpow_of_exponent_ge hQ hQ1.le hp).trans_lt
      largePair_fixed_power_bounds.2.1
    linarith only [hpow, hbase]
  · rw [if_neg hh]
    have hpe : (13 / 4 : ℝ) ≤ p := (le_of_not_gt hh).trans hep
    have hpow := (Real.rpow_le_rpow_of_exponent_ge hQ hQ1.le hpe).trans_lt
      largePair_fixed_power_bounds.2.2
    linarith only [hpow, hbase]

/-- Guard (7), with its exact original rational constants, pays d(Q)>0 and L(Q)<.55 beta. -/
theorem largePair_endpoint_guard_to_real {e p r rUpper : ℝ}
    (he : (27 / 10 : ℝ) ≤ e) (hep : e ≤ p) (hr : 0 ≤ r) (hrU : r ≤ rUpper)
    (ht : 0 < (1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2) * rUpper)
    (htQ : (1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2) * rUpper < 3 / 10)
    (hguard : (1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2) * rUpper <
      (11 / 20 : ℝ) * (e - 2) * (if e < 13 / 4 then (24 / 25 : ℝ) else 49 / 50) *
        (3 / 10 - (1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2) * rUpper)) :
    0 < largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10) ∧
      largePairL p r ((2 : ℝ) ^ (1 / p)) (3 / 10) < 11 * (p - 2) / 20 := by
  let κ := (2 : ℝ) ^ (1 / p)
  let k := 1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2
  let t := k * rUpper
  let w := if e < 13 / 4 then (24 / 25 : ℝ) else 49 / 50
  have he0 : 0 < e := by linarith only [he]
  have hp : (27 / 10 : ℝ) ≤ p := he.trans hep
  have hp0 : 0 < p := by linarith only [hp]
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hn : κ * r ≤ t :=
    (mul_le_mul_of_nonneg_right (largePair_kappa_rational_upper he hep) hr).trans
      (mul_le_mul_of_nonneg_left hrU hk)
  have hw : 0 < w := by dsimp only [w]; split <;> norm_num
  have ht0 : 0 < t := ht
  have htgap : 0 < (3 / 10 : ℝ) - t := sub_pos.mpr htQ
  have hb := largePairB_pos hp0 (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num)
  have hb1 : largePairB p (3 / 10) ≤ 1 :=
    (largePairB_tangent (by linarith only [hp]) (by norm_num) (by norm_num)).trans
      (sub_le_self _ (div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) p) hp0.le))
  have hbase := largePair_endpoint_base_lower he hep
  have hx : κ * largePairB p (3 / 10) * r ≤ t := by
    have hh := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hκ.le hr)
    nlinarith only [hh, hn]
  have hdEq : (3 / 10 : ℝ) * largePairD p r κ (3 / 10) =
      3 / 10 - κ * largePairB p (3 / 10) * r := by
    dsimp only [largePairD, largePairV]
    ring
  have hdlow : (3 / 10 : ℝ) - t ≤ (3 / 10 : ℝ) * largePairD p r κ (3 / 10) := by
    linarith only [hx, hdEq]
  have hd : 0 < largePairD p r κ (3 / 10) := by nlinarith only [hdlow, htgap]
  have hden0 : 0 < (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) * largePairD p r κ (3 / 10) :=
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hb _)) hd
  have hwd : 0 < w * (3 / 10 - t) := mul_pos hw htgap
  have hden : w * (3 / 10 - t) ≤
      (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) * largePairD p r κ (3 / 10) := by
    have h1 := mul_le_mul_of_nonneg_left hdlow hw.le
    have h2 := mul_le_mul_of_nonneg_right hbase.le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) hd.le)
    nlinarith only [h1, h2]
  have hL : largePairL p r κ (3 / 10) ≤ t / (w * (3 / 10 - t)) := by
    unfold largePairL
    apply (div_le_div_iff₀ hden0 hwd).2
    exact (mul_le_mul_of_nonneg_right hn hwd.le).trans (mul_le_mul_of_nonneg_left hden ht0.le)
  have hfinal : t / (w * (3 / 10 - t)) < (11 / 20 : ℝ) * (e - 2) := by
    apply (div_lt_iff₀ hwd).2
    convert! hguard using 1 <;> ring
  refine ⟨hd, (hL.trans_lt hfinal).trans_le ?_⟩
  nlinarith only [hep]

end HlawkaSchatten.AboveExponent
