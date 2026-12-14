/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairAngularRatio
public import HlawkaSchatten.AboveExponent.Comparison.LargePairReferenceRatio
public import HlawkaSchatten.AboveExponent.Comparison.LargePairAngularScalar

/-! # Actual angular domination from the original reference guard -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The scalar reserve and actual ratio transport pay the strict angular smallness bound. -/
theorem largePair_angular_small_ratio {p r κ T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 ≤ r)
    (hκeq : κ = (2 : ℝ) ^ (1 / p)) (hd : 0 < largePairD p r κ (3 / 10))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTU : T ≤ 7 / 10) :
    p * (r / T) ^ (p - 2) < largePairB p T := by
  have hp0 : 0 < p := by linarith only [hp]
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hQ : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTU]
  have hbound := largePair_reference_ratio_bound hp hr hκ.le hd hLU
  have hz : r / (3 / 10 : ℝ) ≤ ((p - 2) / (p - 2 + 20 / 11)) / κ := by
    apply (le_div_iff₀ hκ).2
    convert! hbound using 1 <;> ring
  have hpow := Real.rpow_le_rpow (div_nonneg hr hQ.le) hz
    (by linarith only [hp] : 0 ≤ p - 2)
  have hscalar := largePair_angular_scalar
    (by linarith only [hp] : (7 / 10 : ℝ) ≤ p - 2)
    (by linarith only [hpU] : p - 2 ≤ 9 / 4)
  have hscalar' : p * (((p - 2) / (p - 2 + 20 / 11)) / κ) ^ (p - 2) < (19 / 20 : ℝ) := by
    rw [hκeq]
    convert! hscalar using 1 <;> congr 1 <;> ring
  have hQnum : p * (r / (3 / 10 : ℝ)) ^ (p - 2) < largePairB p (3 / 10) := by
    have hm := mul_le_mul_of_nonneg_left hpow hp0.le
    have hb := largePairB_at_three_tenths hp
    linarith only [hm, hscalar', hb]
  have hratio := largePair_angular_ratio_uniform hp hr hT hTU
  have hm := mul_le_mul_of_nonneg_left hratio hp0.le
  have hQratio : p * ((r / (3 / 10 : ℝ)) ^ (p - 2) / largePairB p (3 / 10)) < 1 := by
    rw [← mul_div_assoc]
    exact (div_lt_one (largePairB_pos hp0 hQ hQ1)).2 hQnum
  have hTratio : p * (r / T) ^ (p - 2) / largePairB p T < 1 := by
    rw [mul_div_assoc]
    exact hm.trans_lt hQratio
  exact (div_lt_one (largePairB_pos hp0 hT0 hT1)).1 hTratio

end HlawkaSchatten.AboveExponent
