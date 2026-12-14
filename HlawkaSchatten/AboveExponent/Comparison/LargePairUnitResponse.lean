/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairUnitDistance

/-! # The full signed off-axis response is paid by the two T endpoints

All Holder, sign, distance, angular and interior-T conditions are internal.
The off-axis row may have either sign and either coordinate may vanish.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten

/-- Actual normalized forward response against the actual reverse and squared-distance lower factors. -/
theorem largePair_unit_response {p r C κ V T x y : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) (hunit : |x| ^ p + |y| ^ p = 1) :
    let L0 := (1 - C ^ (p - 1) * largePairB p T) / T ^ p
    let U := (C * (r / T)) ^ (p - 1)
    T ^ (p - 2) * (L0 - U * (x + y)) ^ 2 ≤
      max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V) * largePairR p r C κ T *
        ((x - largePairV p r T) ^ 2 + (y - largePairV p r T) ^ 2) := by
  dsimp only
  let L0 := (1 - C ^ (p - 1) * largePairB p T) / T ^ p
  let U := (C * (r / T)) ^ (p - 1)
  let v := largePairV p r T
  let η := 2 / κ
  let Z := (x - v) ^ 2 + (y - v) ^ 2
  let M := max ((L0 - U) ^ 2 / (1 - κ * v) ^ 2)
    ((L0 + η * U) ^ 2 / (1 + 2 * η * v + 2 * v ^ 2))
  have hp2 : 2 ≤ p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hT0 : 0 < T := by linarith only [hT]
  have hTU := hTV.trans hVU
  have hT1 : T < 1 := by linarith only [hTU]
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := by rw [hCeq]; exact Real.rpow_pos_of_pos (by positivity) _
  have hbounds := largePair_kappa_eta_bounds hp hpU
  rw [← hκeq] at hbounds
  have hη : 0 ≤ η := div_nonneg (by norm_num) hκ.le
  have hU : 0 ≤ U := Real.rpow_nonneg (mul_nonneg hC.le (div_nonneg hr.le hT0.le)) _
  have hb := largePairB_pos hp0 hT0 hT1
  have hb1 : largePairB p T ≤ 1 := (largePairB_tangent (by linarith only [hp]) hT0 hT1).trans
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hT0.le p) hp0.le))
  have hv : 0 ≤ v := div_nonneg (mul_nonneg hb.le hr.le) hT0.le
  have hvU : v ≤ (1 / 2 : ℝ) := by
    have hz : r / T ≤ (1 / 2 : ℝ) := (div_le_iff₀ hT0).2 (by linarith only [hrU, hT])
    have hh := mul_le_mul_of_nonneg_right hb1 (div_nonneg hr.le hT0.le)
    simp only [one_mul] at hh
    change largePairB p T * r / T ≤ (1 / 2 : ℝ)
    rw [mul_div_assoc]
    exact hh.trans hz
  have hforward := largePair_angular_forward hp hpU hr.le hrU hCeq hκeq hdQ hLU hT hTU
  have hsplit : largePairH p r C T = L0 - U := by
    have hpow : T ^ p = T ^ (p - 1) * T := by
      rw [← Real.rpow_add_one hT0.ne']
      congr 1
      ring
    dsimp only [largePairH, L0, U]
    rw [Real.mul_rpow hC.le (div_nonneg hr.le hT0.le), Real.div_rpow hr.le hT0.le, hpow]
    field_simp [(Real.rpow_pos_of_pos hT0 (p - 1)).ne', hT0.ne']
    <;> ring
  have hL0 : 0 < L0 := by rw [hsplit] at hforward; linarith only [hforward.1, hU]
  have hu := largePair_unit_offaxis hp2 hunit
  rw [← hκeq] at hu
  have hj := abs_le.mp hu.1
  have hηv : η * v < 1 := by
    have hh := mul_le_mul hbounds.2 hvU hv (by norm_num : (0 : ℝ) ≤ 17 / 10)
    linarith only [hh]
  have hf : 0 ≤ L0 - U * (x + y) := by
    have h1 := mul_le_mul_of_nonneg_left hforward.2 hη
    have h2 := mul_lt_mul_of_pos_right hηv hL0
    have h3 := mul_le_mul_of_nonneg_left hj.2 hU
    nlinarith only [h1, h2, h3]
  have hdx := largePairL_uniform hp hr.le hκ.le hV hVU hT hTV hdQ
  have hrx := largePairR_uniform (V := V) (T := T) hp2 hr.le hC.le hκ.le hCeq
    (by norm_num : (0 : ℝ) < 3 / 10) (by linarith only [hVU]) hT hTV hguard hRQ
  have hdist := largePair_unit_distance hp2 hunit hv (by simpa only [hκeq, largePairD, v] using hdx.1)
  rw [← hκeq] at hdist
  have hκsq : κ ^ 2 ≤ 2 := by rw [hκeq]; exact largePair_kappa_sq_le_two hp2
  have henv := largePair_angular_envelope hU hv (by linarith only [hbounds.1]) hκsq hη hdx.1
    hj.1 hf hdist.1 hdist.2
  have hscale1 : (T ^ (p - 2) / largePairR p r C κ T) *
      ((L0 - U) ^ 2 / (1 - κ * v) ^ 2) = largePairK1 p r C κ T := by
    unfold largePairK1
    rw [hsplit]
    dsimp only [largePairD, v]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hscale2 : (T ^ (p - 2) / largePairR p r C κ T) *
      ((L0 + η * U) ^ 2 / (1 + 2 * η * v + 2 * v ^ 2)) = largePairK2 p r C κ T := by
    unfold largePairK2
    dsimp only [L0, U, η, v]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hscale : (T ^ (p - 2) / largePairR p r C κ T) * M =
      max (largePairK1 p r C κ T) (largePairK2 p r C κ T) := by
    rw [show M = max ((L0 - U) ^ 2 / (1 - κ * v) ^ 2)
      ((L0 + η * U) ^ 2 / (1 + 2 * η * v + 2 * v ^ 2)) by rfl,
      mul_max_of_nonneg _ _ (div_nonneg (Real.rpow_nonneg hT0.le _) hrx.2.le), hscale1, hscale2]
  have hpaid := largePair_two_endpoint_bound hp hpU hr hrU hCeq hκeq hV hVU hRQ hdQ hguard hLU hT hTV
  have hZ : 0 ≤ Z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left henv (div_nonneg (Real.rpow_nonneg hT0.le (p - 2)) hrx.2.le)
  have hstep : (T ^ (p - 2) * (L0 - U * (x + y)) ^ 2) / largePairR p r C κ T ≤
      ((T ^ (p - 2) / largePairR p r C κ T) * M) * Z := by
    convert! hm using 1 <;> ring
  rw [hscale] at hstep
  have hfinal := hstep.trans (mul_le_mul_of_nonneg_right hpaid hZ)
  have hh := (div_le_iff₀ hrx.2).1 hfinal
  convert! hh using 1 <;> ring

end HlawkaSchatten.AboveExponent
