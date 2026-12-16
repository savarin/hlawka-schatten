/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SmallPairPayment
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The lower concave tangent and the upper sum bound pay the original small-pair J term. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem concave_power_scaled_tangent {e base z Z M : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hbase : 0 < base) (hz : 0 < z) (hzZ : z ≤ Z)
    (hM : base ^ e ≤ M) :
    z ^ e ≤ M * (1 + e * (Z / base - 1)) := by
  have hratio : 0 < z / base := div_pos hz hbase
  have ht := rpow_one_add_le_one_add_mul_self
    (s := z / base - 1) (by linarith only [hratio]) he0 he1
  rw [show 1 + (z / base - 1) = z / base by ring] at ht
  have hscaled := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hbase.le e)
  have heq : base ^ e * (z / base) ^ e = z ^ e := by
    rw [Real.div_rpow hz.le hbase.le]
    field_simp [(Real.rpow_pos_of_pos hbase e).ne']
  rw [heq] at hscaled
  have hfac0 : 0 ≤ 1 + e * (z / base - 1) := by
    have hprod := mul_nonneg he0 hratio.le
    nlinarith only [he1, hprod]
  have hfac : 1 + e * (z / base - 1) ≤ 1 + e * (Z / base - 1) := by
    have h := mul_le_mul_of_nonneg_left
      (sub_le_sub_right ((div_le_div_iff_of_pos_right hbase).mpr hzZ) 1) he0
    linarith only [h]
  have hM0 : 0 ≤ M := (Real.rpow_nonneg hbase.le e).trans hM
  exact hscaled.trans (mul_le_mul hM hfac hfac0 hM0)

theorem lower_smallPairJ_bound {p r b q qcap baseUpper : ℝ}
    (hp : 2 < p) (hp3 : p ≤ 3) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hq : 0 < q) (hqc : q ≤ qcap) (hbase : (13 / 100 : ℝ) ^ (p - 2) ≤ baseUpper) :
    smallPairJ p r q ≤ (p - 1) / 2 * baseUpper *
      (1 + (p - 2) * ((2 * b + qcap) / (39 / 100) - 1)) := by
  have hz : 0 < (2 * r + q) / 3 := by linarith only [hr, hq]
  have hzZ : (2 * r + q) / 3 ≤ (2 * b + qcap) / 3 := by linarith only [hrb, hqc]
  have ht := concave_power_scaled_tangent (show 0 ≤ p - 2 by linarith only [hp])
    (show p - 2 ≤ 1 by linarith only [hp3]) (by norm_num : (0 : ℝ) < 13 / 100) hz hzZ hbase
  have ht' : ((2 * r + q) / 3) ^ (p - 2) ≤ baseUpper *
      (1 + (p - 2) * ((2 * b + qcap) / (39 / 100) - 1)) := by
    convert ht using 1 <;> ring
  have h := mul_le_mul_of_nonneg_left ht' (show 0 ≤ (p - 1) / 2 by linarith only [hp])
  simpa only [smallPairJ, if_pos hp3, mul_assoc] using h

theorem upper_smallPairJ_formula {p r q : ℝ} (hp3 : 3 ≤ p) :
    smallPairJ p r q = (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)) := by
  by_cases hp : p ≤ 3
  · have he : p = 3 := le_antisymm hp hp3
    subst p
    norm_num [smallPairJ, Real.rpow_one]
    ring
  · simp only [smallPairJ, if_neg hp]

theorem upper_smallPairJ_bound {p r q rb qUpper : ℝ} (hp3 : 3 ≤ p)
    (hr : r ^ (p - 2) ≤ rb) (hq : q ^ (p - 2) ≤ qUpper) :
    smallPairJ p r q ≤ (p - 1) / 6 * (2 * rb + qUpper) := by
  rw [upper_smallPairJ_formula hp3]
  apply mul_le_mul_of_nonneg_left _ (by linarith only [hp3])
  linarith only [hr, hq]

end HlawkaSchatten.AboveExponent.Uniform
