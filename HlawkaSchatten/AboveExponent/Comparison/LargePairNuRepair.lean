/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairHighLScalar

/-! # The original high-L repair for the computed nu variable

The power variable is computed from L, a and kappa. The repair does
not assume a numerical lower bound or an independent logarithmic jet.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem inverse_power_tangent {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    1 - β * a ≤ (1 + a) ^ (-β) := by
  have hu : 0 < 1 + a := by linarith
  have hl := Real.log_le_sub_one_of_pos hu
  have hm := mul_le_mul_of_nonneg_left hl hβ
  have he : Real.exp (-β * a) ≤ (1 + a) ^ (-β) := by
    rw [Real.rpow_def_of_pos hu]
    apply Real.exp_le_exp.mpr
    nlinarith only [hm]
  have ht := Real.add_one_le_exp (-β * a)
  linarith only [he, ht]

private theorem computed_nu_lower {β L a κ : ℝ}
    (hβ : 0 ≤ β) (hL : 0 < L) (ha : 0 ≤ a) (hκ : 0 < κ)
    (hν : (L / (κ * (1 + a + L))) ^ (β + 1) < 1) :
    ((L / (1 + L)) ^ (β + 1) / κ ^ (β + 1)) * (1 + a) ^ (-β) ≤
      (1 + a) * (L / (κ * (1 + a + L))) ^ (β + 1) /
        (1 - (L / (κ * (1 + a + L))) ^ (β + 1)) := by
  have hu : 0 < 1 + a := by linarith
  have hl1 : 0 < 1 + L := by linarith
  have huL : 0 < 1 + a + L := by linarith
  have hden : κ * (1 + a + L) ≤ κ * (1 + a) * (1 + L) := by
    have hh := mul_nonneg ha hL.le
    have hb : 1 + a + L ≤ (1 + a) * (1 + L) := by nlinarith only [hh]
    have hm := mul_le_mul_of_nonneg_left hb hκ.le
    nlinarith only [hm]
  have hbase : (L / (1 + L)) / (κ * (1 + a)) ≤ L / (κ * (1 + a + L)) := by
    have hh := div_le_div_of_nonneg_left hL.le (mul_pos hκ huL) hden
    convert! hh using 1 <;> field_simp [hl1.ne', hu.ne', hκ.ne'] <;> ring
  have hp := Real.rpow_le_rpow
    (div_nonneg (div_nonneg hL.le hl1.le) (mul_pos hκ hu).le) hbase (by linarith : 0 ≤ β + 1)
  have hm := mul_le_mul_of_nonneg_left hp hu.le
  have he : (1 + a) * ((L / (1 + L)) / (κ * (1 + a))) ^ (β + 1) =
      ((L / (1 + L)) ^ (β + 1) / κ ^ (β + 1)) * (1 + a) ^ (-β) := by
    rw [Real.div_rpow (div_nonneg hL.le hl1.le) (mul_pos hκ hu).le,
      Real.mul_rpow hκ.le hu.le, Real.rpow_add_one hu.ne', Real.rpow_neg hu.le]
    field_simp [hu.ne', (Real.rpow_pos_of_pos hκ (β + 1)).ne',
      (Real.rpow_pos_of_pos hu β).ne']
  rw [he] at hm
  have hn0 : 0 ≤ (L / (κ * (1 + a + L))) ^ (β + 1) := Real.rpow_nonneg (by positivity) _
  have hprod : 0 ≤ (1 + a) * (L / (κ * (1 + a + L))) ^ (β + 1) := mul_nonneg hu.le hn0
  apply hm.trans
  apply (le_div_iff₀ (sub_pos.mpr hν)).2
  nlinarith only [mul_nonneg hprod hn0]

/-- The high-L repair holds for the original computed nu and all original closed scalar guards. -/
theorem largePair_highL_repair {β M L a κ : ℝ}
    (hβ : (7 / 10 : ℝ) ≤ β) (hβU : β ≤ 9 / 4) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hκ : 0 < κ) (hκU : κ ^ (β + 1) ≤ 17 / 10)
    (hL : 4 * β / 9 ≤ L) (hLU : L ≤ 11 * β / 20)
    (hν : (L / (κ * (1 + a + L))) ^ (β + 1) < 1) :
    (122 / 85 : ℝ) * L * (1 - β * a) ≤
      (β + 4 + M + 2 * L) * (β + 1) *
        ((1 + a) * (L / (κ * (1 + a + L))) ^ (β + 1) /
          (1 - (L / (κ * (1 + a + L))) ^ (β + 1))) := by
  have hβ0 : 0 < β := by linarith only [hβ]
  have hL0 : 0 < L := by nlinarith only [hL, hβ0]
  let ν : ℝ := (L / (κ * (1 + a + L))) ^ (β + 1)
  let y : ℝ := (1 + a) * ν / (1 - ν)
  have hy0 : 0 ≤ y := by
    dsimp only [y, ν]
    exact div_nonneg (mul_nonneg (by linarith only [ha]) (Real.rpow_nonneg (by positivity) _))
      (sub_pos.mpr hν).le
  change (122 / 85 : ℝ) * L * (1 - β * a) ≤ (β + 4 + M + 2 * L) * (β + 1) * y
  have hc0 : 0 ≤ (β + 4 + 2 * L) * (β + 1) := by positivity
  have hMterm : 0 ≤ M * (β + 1) * y := by positivity
  by_cases ht : 0 ≤ 1 - β * a
  · have hlow := computed_nu_lower hβ0.le hL0 ha hκ hν
    have hinv := inverse_power_tangent hβ0.le ha
    have hconst : 0 ≤ (L / (1 + L)) ^ (β + 1) / κ ^ (β + 1) := by positivity
    have hytan : ((L / (1 + L)) ^ (β + 1) / κ ^ (β + 1)) * (1 - β * a) ≤ y :=
      (mul_le_mul_of_nonneg_left hinv hconst).trans hlow
    have hscalar := largePair_highL_scalar hβ hβU (Real.rpow_pos_of_pos hκ _) hκU hL hLU
    have hc : (122 / 85 : ℝ) * L <
        (β + 4 + 2 * L) * (β + 1) * (L / (1 + L)) ^ (β + 1) / κ ^ (β + 1) := by
      apply (lt_div_iff₀ (Real.rpow_pos_of_pos hκ _)).2
      have hh := (lt_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hκ _) hL0)).1 hscalar
      nlinarith only [hh]
    have hm := mul_le_mul_of_nonneg_right hc.le ht
    have hy := mul_le_mul_of_nonneg_left hytan hc0
    simp only [div_eq_mul_inv] at hm hy
    nlinarith only [hm, hy, hMterm]
  · have hneg : (122 / 85 : ℝ) * L * (1 - β * a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge ht)
    exact hneg.trans (by positivity)

end HlawkaSchatten.AboveExponent
