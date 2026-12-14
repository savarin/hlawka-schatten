/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairEndpointMaximum
public import HlawkaSchatten.AboveExponent.Comparison.LargePairAngular

/-! # Both actual angular endpoints are paid by two actual T endpoints -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def largePairK2 (p r C κ T : ℝ) : ℝ :=
  T ^ (p - 2) *
    (((1 - C ^ (p - 1) * largePairB p T) / T ^ p) +
      (2 / κ) * (C * (r / T)) ^ (p - 1)) ^ 2 /
    (largePairR p r C κ T *
      (1 + 2 * (2 / κ) * largePairV p r T + 2 * largePairV p r T ^ 2))

/-- The negative actual angular endpoint is dominated on the full original closed chart. -/
theorem largePairK2_le_K1 {p r C κ T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 ≤ r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTU : T ≤ 7 / 10) :
    largePairK2 p r C κ T ≤ largePairK1 p r C κ T := by
  have hp0 : 0 < p := by linarith only [hp]
  have hT0 : 0 < T := by linarith only [hT]
  have hT1 : T < 1 := by linarith only [hTU]
  have hC : 0 < C := by rw [hCeq]; exact Real.rpow_pos_of_pos (by positivity) _
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hη : 0 ≤ 2 / κ := div_nonneg (by norm_num) hκ.le
  have hbounds := largePair_kappa_eta_bounds hp hpU
  rw [← hκeq] at hbounds
  have hdx := largePairL_uniform (V := 7 / 10) hp hr hκ.le (by norm_num) le_rfl hT hTU hdQ
  have hrx := largePairR_uniform (V := 7 / 10) (T := T) (by linarith only [hp]) hr hC.le hκ.le hCeq
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num) hT hTU hguard hRQ
  have hforward := largePair_angular_forward hp hpU hr hrU hCeq hκeq hdQ hLU hT hTU
  let U := (C * (r / T)) ^ (p - 1)
  let L0 := (1 - C ^ (p - 1) * largePairB p T) / T ^ p
  have hU : 0 ≤ U := Real.rpow_nonneg (mul_nonneg hC.le (div_nonneg hr hT0.le)) _
  have hsplit : largePairH p r C T = L0 - U := by
    have hpow : T ^ p = T ^ (p - 1) * T := by
      rw [← Real.rpow_add_one hT0.ne']
      congr 1
      ring
    dsimp only [largePairH, L0, U]
    rw [Real.mul_rpow hC.le (div_nonneg hr hT0.le), Real.div_rpow hr hT0.le, hpow]
    field_simp [(Real.rpow_pos_of_pos hT0 (p - 1)).ne', hT0.ne']
    <;> ring
  have hL0 : 0 < L0 := by rw [hsplit] at hforward; linarith only [hforward.1, hU]
  have hb := largePairB_pos hp0 hT0 hT1
  have hb1 : largePairB p T ≤ 1 := (largePairB_tangent (by linarith only [hp]) hT0 hT1).trans
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hT0.le p) hp0.le))
  have hv : 0 ≤ largePairV p r T := div_nonneg (mul_nonneg hb.le hr) hT0.le
  have hvU : largePairV p r T ≤ (1 / 2 : ℝ) := by
    have hz : r / T ≤ (1 / 2 : ℝ) := (div_le_iff₀ hT0).2 (by linarith only [hrU, hT])
    have hh := mul_le_mul_of_nonneg_right hb1 (div_nonneg hr hT0.le)
    simp only [one_mul] at hh
    change largePairB p T * r / T ≤ (1 / 2 : ℝ)
    rw [mul_div_assoc]
    exact hh.trans hz
  have hprod : κ * (2 / κ) = 2 := mul_div_cancel₀ _ hκ.ne'
  have hsquare := largePair_angular_endpoint_sq hL0 hU hv hvU hbounds.1 hη hbounds.2
    hprod hdx.1 hforward.2
  rw [← hsplit] at hsquare
  have hang : 0 < 1 + 2 * (2 / κ) * largePairV p r T + 2 * largePairV p r T ^ 2 := by
    have hh := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη) hv
    nlinarith only [hh, sq_nonneg (largePairV p r T)]
  unfold largePairK2 largePairK1
  change T ^ (p - 2) * (L0 + (2 / κ) * U) ^ 2 /
      (largePairR p r C κ T * (1 + 2 * (2 / κ) * largePairV p r T + 2 * largePairV p r T ^ 2)) ≤ _
  apply (div_le_div_iff₀ (mul_pos hrx.2 hang) (mul_pos hrx.2 (sq_pos_of_pos hdx.1))).2
  have hh := mul_le_mul_of_nonneg_left hsquare
    (mul_nonneg (Real.rpow_nonneg hT0.le (p - 2)) hrx.2.le)
  simpa only [largePairD, mul_assoc, mul_left_comm, mul_comm] using hh

/-- Both angular endpoint functions on the whole interval need only the two original T endpoints. -/
theorem largePair_two_endpoint_bound {p r C κ V T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) :
    max (largePairK1 p r C κ T) (largePairK2 p r C κ T) ≤
      max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V) := by
  rw [max_eq_left (largePairK2_le_K1 hp hpU hr.le hrU hCeq hκeq hRQ hdQ hguard hLU hT (hTV.trans hVU))]
  exact largePairK1_le_max_endpoints hp hpU hr hrU hCeq hκeq hV hVU hRQ hdQ hguard hLU hT hTV

end HlawkaSchatten.AboveExponent
