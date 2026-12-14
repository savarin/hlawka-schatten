/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Quantitative bootstrap in the original mixed two-short-input corner

The actual angular and length equations supply the two displayed
hypotheses. No DDD-only inequality is substituted for them.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- Original corner inequality(1) forces the long length above.92 and angular size below.5. -/
theorem mixed_corner_bootstrap {s a R Q c : ℝ} (hs : 1 < s) (hs2 : s ≤ 2)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (ha : a ∈ Set.Icc (1 - R) 1)
    (hQ : 0 ≤ Q) (hc : c ∈ Set.Icc (0 : ℝ) (283 / 100))
    (hlength : 1 - a ≤ R * Q) (hangular : a * Q ^ (s - 1) ≤ c * R) :
    (23 / 25 : ℝ) < a ∧ Q < 1 / 2 := by
  have ha0 : 0 < a := by linarith only [hR.2, ha.1]
  have hprod := mul_le_mul hc.2 hR.2 hR.1.le (by norm_num : (0 : ℝ) ≤ 283 / 100)
  have hsmall : c * R < a := by nlinarith only [hprod, hR.2, ha.1]
  have he : 0 < s - 1 := sub_pos.mpr hs
  have hQ1 : Q < 1 := by
    by_contra hn
    have hp := Real.rpow_le_rpow zero_le_one (le_of_not_gt hn) he.le
    rw [Real.one_rpow] at hp
    have hm := mul_le_mul_of_nonneg_left hp ha0.le
    nlinarith only [hm, hsmall, hangular]
  have hpower : Q ≤ Q ^ (s - 1) := by
    have hh := Real.rpow_le_rpow_of_exponent_ge' hQ hQ1.le he.le
      (by linarith only [hs2] : s - 1 ≤ 1)
    simpa only [Real.rpow_one] using hh
  have hQa : a * Q ≤ c * R :=
    (mul_le_mul_of_nonneg_left hpower ha0.le).trans hangular
  have hfirst := mul_le_mul_of_nonneg_left hlength ha0.le
  have hsecond := mul_le_mul_of_nonneg_right hQa hR.1.le
  have hreserve : a * (1 - a) ≤ c * R ^ 2 := by nlinarith only [hfirst, hsecond]
  have hR2 := pow_le_pow_left₀ hR.1.le hR.2 2
  have hupper := mul_le_mul hc.2 hR2 (sq_nonneg R) (by norm_num : (0 : ℝ) ≤ 283 / 100)
  have ha92 : (23 / 25 : ℝ) < a := by
    by_contra hn
    have hlo : (2 / 25 : ℝ) ≤ a := by linarith only [ha.1, hR.2]
    have hmul := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_gt hn)) (sub_nonneg.mpr hlo)
    nlinarith only [hmul, hreserve, hupper]
  refine ⟨ha92, ?_⟩
  by_contra hn
  have hhalf := mul_le_mul_of_nonneg_left (le_of_not_gt hn) ha0.le
  nlinarith only [hhalf, hQa, hprod, ha92]

/-- The mixed angular inequality pays the original variable-exponent row-error bound. -/
theorem mixed_corner_power_upper {s a R Q c : ℝ} (hs : 1 < s)
    (ha : (23 / 25 : ℝ) ≤ a) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hc : 0 ≤ c)
    (hangular : a * Q ^ (s - 1) ≤ c * R) :
    Q ^ (s + 1) ≤ (c * R / (23 / 25 : ℝ)) ^ ((s + 1) / (s - 1)) := by
  have ha0 : 0 < a := by linarith only [ha]
  have he : 0 < s - 1 := sub_pos.mpr hs
  have hq : 0 < (s + 1) / (s - 1) := div_pos (by linarith only [hs]) he
  have hbase : Q ^ (s - 1) ≤ c * R / (23 / 25 : ℝ) := by
    have hfirst : Q ^ (s - 1) ≤ c * R / a :=
      (le_div_iff₀ ha0).mpr (by nlinarith only [hangular])
    exact hfirst.trans (div_le_div_of_nonneg_left (mul_nonneg hc hR) (by norm_num) ha)
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hQ _) hbase hq.le
  rw [← Real.rpow_mul hQ] at hp
  have hid : (s - 1) * ((s + 1) / (s - 1)) = s + 1 := by field_simp [he.ne']
  rw [hid] at hp
  exact hp

/-- The original bootstrap bound is smaller than R on the whole original short-length interval. -/
theorem mixed_corner_power_lt_length {s R c : ℝ} (hs : 1 < s) (hs2 : s ≤ 2)
    (hR : R ∈ Set.Ioc (0 : ℝ) (4 / 25)) (hc : c ∈ Set.Icc (0 : ℝ) (283 / 100)) :
    (c * R / (23 / 25 : ℝ)) ^ ((s + 1) / (s - 1)) < R := by
  let B := c * R / (23 / 25 : ℝ)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg hc.1 hR.1.le) (by norm_num)
  have hprod := mul_le_mul hc.2 hR.2 hR.1.le (by norm_num : (0 : ℝ) ≤ 283 / 100)
  have hB1 : B ≤ 1 := by dsimp only [B]; norm_num; nlinarith only [hprod]
  have hq : (3 : ℝ) ≤ (s + 1) / (s - 1) := by
    apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
    linarith only [hs2]
  have hpow := Real.rpow_le_rpow_of_exponent_ge' hB hB1 (by norm_num : (0 : ℝ) ≤ 3) hq
  rw [Real.rpow_ofNat] at hpow
  have hbase : B ≤ (283 / 92 : ℝ) * R := by
    have hm := mul_le_mul_of_nonneg_right hc.2 hR.1.le
    dsimp only [B]
    norm_num
    nlinarith only [hm]
  have hcube := pow_le_pow_left₀ hB hbase 3
  have hR2 := pow_le_pow_left₀ hR.1.le hR.2 2
  have hratio : (283 / 92 : ℝ) ^ 3 * R ^ 2 < 1 := by nlinarith only [hR2]
  have hstrict := mul_pos hR.1 (sub_pos.mpr hratio)
  have hlast : ((283 / 92 : ℝ) * R) ^ 3 < R := by nlinarith only [hstrict]
  exact (hpow.trans hcube).trans_lt hlast

end HlawkaSchatten.AboveExponent
