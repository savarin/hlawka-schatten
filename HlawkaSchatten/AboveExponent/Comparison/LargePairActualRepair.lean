/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairNuRepair
public import HlawkaSchatten.AboveExponent.Comparison.LargePairMonotonic

/-! # The high-L repair for the actual large-pair response

The reverse slope sign follows from the actual response derivative.
The power variable is identified with the actual coordinate v.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem actualL_nonneg {p r κ T : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hκ : 0 < κ) (hT : 0 < T) (hT1 : T < 1) (hd : 0 < largePairD p r κ T) :
    0 ≤ largePairL p r κ T := by
  have hb := largePairB_pos hp hT hT1
  unfold largePairL
  exact div_nonneg (mul_nonneg hκ.le hr)
    (mul_pos (mul_pos hT (Real.rpow_pos_of_pos hb _)) hd).le

/-- The actual coordinate v is determined by the actual logarithmic denominator slope. -/
theorem largePairV_of_L {p r κ T : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hκ : 0 < κ) (hT : 0 < T) (hT1 : T < 1) (hd : 0 < largePairD p r κ T) :
    largePairV p r T = largePairL p r κ T /
      (κ * (1 + T ^ p / (1 - T ^ p) + largePairL p r κ T)) := by
  have hL := actualL_nonneg hp hr hκ hT hT1 hd
  have htp : T ^ p < 1 := Real.rpow_lt_one hT.le hT1 hp
  have ha : 0 ≤ T ^ p / (1 - T ^ p) :=
    div_nonneg (Real.rpow_nonneg hT.le _) (sub_pos.mpr htp).le
  have hsum : 0 < 1 + T ^ p / (1 - T ^ p) + largePairL p r κ T := by linarith
  have hh := largePairD_log_derivative (r := r) (κ := κ) hp hT hT1 hd
  rw [(hasDerivAt_largePairD (r := r) (κ := κ) hp hT hT1).deriv] at hh
  have he : (1 + T ^ p / (1 - T ^ p)) * κ * largePairV p r T /
      largePairD p r κ T = largePairL p r κ T := by
    convert! hh using 1 <;> field_simp [hT.ne'] <;> ring
  have hm := (div_eq_iff hd.ne').1 he
  dsimp only [largePairD] at hm
  apply (eq_div_iff (mul_pos hκ hsum).ne').2
  nlinarith only [hm]

private theorem kappa_pred_power {p κ : ℝ} (hp : 0 < p)
    (hκeq : κ = (2 : ℝ) ^ (1 / p)) : κ ^ (p - 1) = 2 / κ := by
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hpw : κ ^ p = (2 : ℝ) := by
    rw [hκeq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hp.ne', Real.rpow_one]
  apply (eq_div_iff hκ.ne').2
  rw [← Real.rpow_add_one hκ.ne', show p - 1 + 1 = p by ring]
  exact hpw

/-- The original high-L critical repair has no independent slope, power or derivative premise. -/
theorem largePair_actual_highL_repair {p r C κ Q T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 ≤ r)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hQ : 0 ≤ Q) (hT : 0 < T) (hT1 : T < 1) (hQT : Q ≤ T)
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * Q ^ (p - 1))
    (hR : 0 < largePairR p r C κ T) (hd : 0 < largePairD p r κ T)
    (hL : 4 * (p - 2) / 9 ≤ largePairL p r κ T)
    (hLU : largePairL p r κ T ≤ 11 * (p - 2) / 20) :
    (122 / 85 : ℝ) * largePairL p r κ T * (1 - (p - 2) * (T ^ p / (1 - T ^ p))) ≤
      (p + 2 + largePairM p r C κ T + 2 * largePairL p r κ T) * (p - 1) *
        ((1 + T ^ p / (1 - T ^ p)) * largePairV p r T ^ (p - 1) /
          (1 - largePairV p r T ^ (p - 1))) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 ≤ C := by
    rw [hCeq]
    exact (Real.rpow_pos_of_pos (by positivity) _).le
  have htp : T ^ p < 1 := Real.rpow_lt_one hT.le hT1 hp0
  have ha : 0 ≤ T ^ p / (1 - T ^ p) :=
    div_nonneg (Real.rpow_nonneg hT.le _) (sub_pos.mpr htp).le
  have hbounds := largePair_kappa_eta_bounds hp hpU
  rw [← hκeq] at hbounds
  have hκ1 : 1 ≤ κ := by linarith only [hbounds.1]
  have hderiv := largePairR_deriv_nonneg (p := p) (r := r) (C := C) (κ := κ) (Q := Q)
    (by linarith only [hp])
    hr hC hκ.le hCeq hQ hT hT1 hQT hguard
  have hM : 0 ≤ largePairM p r C κ T := by
    unfold largePairM
    exact div_nonneg (mul_nonneg hT.le hderiv) hR.le
  have hv0 : 0 ≤ largePairV p r T := by
    unfold largePairV
    exact div_nonneg (mul_nonneg (largePairB_pos hp0 hT hT1).le hr) hT.le
  have hkv : κ * largePairV p r T < 1 := by
    dsimp only [largePairD] at hd
    linarith only [hd]
  have hv1 : largePairV p r T < 1 := by
    have hh := mul_nonneg (sub_nonneg.mpr hκ1) hv0
    nlinarith only [hh, hkv]
  have hn : largePairV p r T ^ (p - 1) < 1 :=
    Real.rpow_lt_one hv0 hv1 (by linarith only [hp])
  have hv := largePairV_of_L hp0 hr hκ hT hT1 hd
  have hpred : p - 2 + 1 = p - 1 := by ring
  have hkpow : κ ^ (p - 2 + 1) ≤ (17 / 10 : ℝ) := by
    rw [hpred, kappa_pred_power hp0 hκeq]
    exact hbounds.2
  have hh := largePair_highL_repair (β := p - 2) (L := largePairL p r κ T)
    (M := largePairM p r C κ T)
    (a := T ^ p / (1 - T ^ p)) (κ := κ)
    (by linarith only [hp] : (7 / 10 : ℝ) ≤ p - 2)
    (by linarith only [hpU] : p - 2 ≤ 9 / 4) hM ha hκ hkpow hL hLU
    (by rw [hpred, ← hv]; exact hn)
  rw [← hv] at hh
  convert! hh using 1 <;> simp only [hpred] <;> ring

end HlawkaSchatten.AboveExponent
