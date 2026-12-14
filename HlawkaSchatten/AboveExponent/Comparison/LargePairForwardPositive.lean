/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairAngularBound

/-! # Actual forward positivity and U<=v L0 on the full endpoint chart -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original reference normalization and Q guard pay H>0 and angular domination. -/
theorem largePair_angular_forward {p r C κ T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 ≤ r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hd : 0 < largePairD p r κ (3 / 10))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTU : T ≤ 7 / 10) :
    0 < largePairH p r C T ∧
      (C * (r / T)) ^ (p - 1) ≤
        largePairV p r T * ((1 - C ^ (p - 1) * largePairB p T) / T ^ p) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs : 0 < p - 1 := by linarith only [hp]
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTU]
  have hC : 0 < C := by
    rw [hCeq]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hC1 : C ≤ 1 := by
    rw [hCeq]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by have := Real.rpow_nonneg hr p; linarith)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp0.le)
  have hc : 0 < C ^ (p - 1) := Real.rpow_pos_of_pos hC _
  have hc1 : C ^ (p - 1) ≤ 1 := Real.rpow_le_one hC.le hC1 hs.le
  have hz : 0 ≤ r / T := div_nonneg hr hT0.le
  have hzU : r / T < (1 / 2 : ℝ) := (div_lt_iff₀ hT0).2 (by linarith only [hrU, hT])
  have hb := largePairB_pos hp0 hT0 hT1
  have hb1 : largePairB p T ≤ 1 := (largePairB_tangent (by linarith only [hp]) hT0 hT1).trans
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hT0.le p) hp0.le))
  have hv : 0 ≤ largePairV p r T := by
    dsimp only [largePairV]
    exact div_nonneg (mul_nonneg hb.le hr) hT0.le
  have hvU : largePairV p r T < (1 / 2 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hb1 hz
    dsimp only [largePairV]
    rw [mul_div_assoc]
    simp only [one_mul] at hh
    exact hh.trans_lt hzU
  let L0 := (1 - C ^ (p - 1) * largePairB p T) / T ^ p
  have hL0 := largePairL0_lower (c := C ^ (p - 1)) (by linarith only [hp]) hT0 hT1 hc.le hc1
  have hL0pos : 0 < L0 := lt_of_lt_of_le (div_pos hc hp0) hL0
  have hpred : (r / T) ^ (p - 1) = (r / T) ^ (p - 2) * (r / T) := by
    rw [← Real.rpow_add_one' hz (show p - 2 + 1 ≠ 0 by linarith only [hp])]
    congr 1
    ring
  have hsmall := largePair_angular_small_ratio hp hpU hr hκeq hd hLU hT hTU
  have hUlower : (C * (r / T)) ^ (p - 1) ≤ largePairV p r T * (C ^ (p - 1) / p) := by
    rw [Real.mul_rpow hC.le hz, hpred]
    dsimp only [largePairV]
    rw [show largePairB p T * r / T * (C ^ (p - 1) / p) =
      (largePairB p T * (r / T) * C ^ (p - 1)) / p by ring]
    apply (le_div_iff₀ hp0).2
    have hh := mul_le_mul_of_nonneg_left hsmall.le (mul_nonneg hc.le hz)
    nlinarith only [hh]
  have hUv : (C * (r / T)) ^ (p - 1) ≤ largePairV p r T * L0 :=
    hUlower.trans (mul_le_mul_of_nonneg_left hL0 hv)
  have hH : largePairH p r C T = L0 - (C * (r / T)) ^ (p - 1) := by
    have hpow : T ^ p = T ^ (p - 1) * T := by
      rw [← Real.rpow_add_one hT0.ne']
      congr 1
      ring
    dsimp only [largePairH, L0]
    rw [Real.mul_rpow hC.le hz, Real.div_rpow hr hT0.le, hpow]
    field_simp [(Real.rpow_pos_of_pos hT0 (p - 1)).ne', hT0.ne']
    <;> ring
  refine ⟨?_, hUv⟩
  rw [hH]
  have hh := mul_lt_mul_of_pos_right hvU hL0pos
  linarith only [hUv, hh, hL0pos]

end HlawkaSchatten.AboveExponent
