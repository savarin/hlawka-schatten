/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairKernelFunction

/-! Cancel the original endpoint powers before applying the paid joint numerator budget. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem largePairK1_raw_response {p r C k T : ℝ} (hT : 0 < T)
    (hP : 0 < 1 - C * largePairB p T ^ (p - 1) - k * r * C * T ^ (p - 1))
    (hd : 0 < largePairD p r k T) :
    largePairK1 p r C k T =
      (1 - C ^ (p - 1) * (largePairB p T + r ^ (p - 1) * T)) ^ 2 /
        ((1 - C * largePairB p T ^ (p - 1) - k * r * C * T ^ (p - 1)) *
          (T * largePairD p r k T) ^ 2) := by
  have hTp : 0 < T ^ p := Real.rpow_pos_of_pos hT _
  have hpower : T ^ (p - 2) = T ^ p / T ^ (2 : ℕ) := by
    apply (eq_div_iff (pow_ne_zero 2 hT.ne')).mpr
    rw [← Real.rpow_natCast, ← Real.rpow_add hT]
    congr 1
    norm_num
  dsimp only [largePairK1, largePairH, largePairR]
  rw [hpower]
  field_simp [hTp.ne', hP.ne', hd.ne', hT.ne']
  <;> ring

theorem pair_kernel_budget {p T H P d A1 A2 E B v z : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hB : 0 < B) (hA2 : 0 < A2) (hE : 0 < E)
    (hH0 : 0 ≤ H) (hH : H ≤ A1 / p) (hP : A2 / (T * B) ≤ P) (hd : E / p ≤ d)
    (hv : 0 ≤ v) (hz : 0 < z)
    (hpaid : z * A1 ^ 2 * B * T < 4 * v * A2 * E ^ 2) :
    H ^ 2 / (P * d ^ 2) ≤ 4 * v / z := by
  have hP0 : 0 < P := (div_pos hA2 (mul_pos hT hB)).trans_le hP
  have hd0 : 0 < d := (div_pos hE hp).trans_le hd
  have hA1 : 0 ≤ A1 / p := hH0.trans hH
  have hHsq : H ^ 2 ≤ (A1 / p) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hH) (add_nonneg hA1 hH0)
    nlinarith only [h]
  have hdsq : (E / p) ^ 2 ≤ d ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hd) (add_nonneg hd0.le (div_pos hE hp).le)
    nlinarith only [h]
  have hden := mul_le_mul hP hdsq (sq_nonneg _) hP0.le
  have hden0 : 0 < (A2 / (T * B)) * (E / p) ^ 2 :=
    mul_pos (div_pos hA2 (mul_pos hT hB)) (sq_pos_of_pos (div_pos hE hp))
  have hratio : H ^ 2 / (P * d ^ 2) ≤
      (A1 / p) ^ 2 / ((A2 / (T * B)) * (E / p) ^ 2) :=
    (div_le_div_of_nonneg_right hHsq (mul_pos hP0 (sq_pos_of_pos hd0)).le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hden0 hden)
  have he : (A1 / p) ^ 2 / ((A2 / (T * B)) * (E / p) ^ 2) =
      (A1 ^ 2 * B * T) / (A2 * E ^ 2) := by
    field_simp [hp.ne', hT.ne', hB.ne', hA2.ne', hE.ne']
    <;> ring
  rw [he] at hratio
  have hbudget : (A1 ^ 2 * B * T) / (A2 * E ^ 2) ≤ 4 * v / z := by
    apply (div_le_div_iff₀ (mul_pos hA2 (sq_pos_of_pos hE)) hz).mpr
    nlinarith only [hpaid]
  exact hratio.trans hbudget

end HlawkaSchatten.AboveExponent.Uniform
