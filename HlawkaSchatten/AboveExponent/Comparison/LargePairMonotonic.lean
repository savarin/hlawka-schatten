/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairBasicBounds
public import HlawkaSchatten.AboveExponent.Comparison.LargePairLogSlopes

/-! # Nonnegative derivatives of the actual large-pair responses

The two original Q guards pay the reference errors. All derivatives
are those of the actual functions, with the reference normalization fixed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem reciprocal_tangent {b : ℝ} (hb : 0 < b) : 2 - b ≤ b⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ hb).2
  nlinarith only [sq_nonneg (b - 1)]

private theorem forward_base_tangent {p b : ℝ} (hp : 2 ≤ p) (hb : 0 < b) :
    p ≤ b ^ (1 - p) + (p - 1) * b := by
  have hs : 1 ≤ p - 1 := by linarith
  have hh := one_add_mul_self_le_rpow_one_add
    (show -(1 : ℝ) ≤ b⁻¹ - 1 by have := inv_pos.mpr hb; linarith) hs
  have he : 1 + (b⁻¹ - 1) = b⁻¹ := by ring
  rw [he, ← Real.rpow_neg_eq_inv_rpow, show -(p - 1) = 1 - p by ring] at hh
  have hmul := mul_le_mul_of_nonneg_left (reciprocal_tangent hb) (by linarith : 0 ≤ p - 1)
  nlinarith only [hh, hmul]

private theorem reverse_base_tangent {p b : ℝ} (hp : 2 ≤ p) (hb : 0 < b) :
    p ≤ b ^ (p - 1) + (p - 1) * b⁻¹ := by
  have hh := one_add_mul_self_le_rpow_one_add
    (show -(1 : ℝ) ≤ b - 1 by linarith) (show 1 ≤ p - 1 by linarith)
  rw [show 1 + (b - 1) = b by ring] at hh
  have hmul := mul_le_mul_of_nonneg_left (reciprocal_tangent hb) (by linarith : 0 ≤ p - 1)
  nlinarith only [hh, hmul]

private theorem forward_derivative_numerator {p r C T : ℝ}
    (hp : 0 < p) (hr : 0 ≤ r) (hT : 0 < T) (hT1 : T < 1) :
    T ^ p * (T * deriv (largePairH p r C) T) =
      C ^ (p - 1) * (largePairB p T ^ (1 - p) + (p - 1) * largePairB p T +
        (p - 1) * r ^ (p - 1) * T) - p := by
  have hb := largePairB_pos hp hT hT1
  have hP := (Real.rpow_pos_of_pos hT p).ne'
  have hs := (Real.rpow_pos_of_pos hT (p - 1)).ne'
  have hTP : T ^ p = T * T ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  have hrat : T ^ p * (r / T) ^ (p - 1) = r ^ (p - 1) * T := by
    rw [Real.div_rpow hr hT.le, hTP]
    field_simp [hs]
  have hZB : largePairB p T ^ (1 - p) * (1 - T ^ p) = largePairB p T := by
    rw [← largePairB_rpow hp hT hT1, ← Real.rpow_add hb,
      show 1 - p + p = (1 : ℝ) by ring, Real.rpow_one]
  have hnorm : T ^ p * largePairH p r C T =
      1 - C ^ (p - 1) * (largePairB p T + r ^ (p - 1) * T) := by
    unfold largePairH
    exact mul_div_cancel₀ _ hP
  have hh := congrArg (fun z : ℝ => T ^ p * z)
    (largePairH_weighted_derivative (r := r) (C := C) hp hr hT hT1)
  have he : T ^ p * (C ^ (p - 1) *
      (largePairB p T ^ (1 - p) - (r / T) ^ (p - 1))) =
      C ^ (p - 1) * (T ^ p * largePairB p T ^ (1 - p) - r ^ (p - 1) * T) := by
    calc
      _ = C ^ (p - 1) * (T ^ p * largePairB p T ^ (1 - p) -
          T ^ p * (r / T) ^ (p - 1)) := by ring
      _ = _ := by rw [hrat]
  rw [he] at hh
  have hPZ : T ^ p * largePairB p T ^ (1 - p) =
      largePairB p T ^ (1 - p) - largePairB p T := by nlinarith only [hZB]
  have hh' : p * (T ^ p * largePairH p r C T) +
      T ^ p * (T * deriv (largePairH p r C) T) =
      C ^ (p - 1) * (T ^ p * largePairB p T ^ (1 - p) - r ^ (p - 1) * T) := by
    nlinarith only [hh]
  rw [hnorm, hPZ] at hh'
  nlinarith only [hh']

private theorem reverse_derivative_numerator {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    T ^ p * (T * deriv (largePairR p r C κ) T) =
      C * (largePairB p T ^ (p - 1) + (p - 1) * (largePairB p T)⁻¹ +
        κ * r * T ^ (p - 1)) - p := by
  have hb := largePairB_pos hp hT hT1
  have hP := (Real.rpow_pos_of_pos hT p).ne'
  have hTP : T ^ p = T * T ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  have hbpred : largePairB p T ^ (p - 1) * largePairB p T = 1 - T ^ p := by
    rw [← Real.rpow_add_one hb.ne']
    convert! largePairB_rpow hp hT hT1 using 1 <;> congr 1 <;> ring
  have hbase : T ^ p * (largePairB p T)⁻¹ =
      (largePairB p T)⁻¹ - largePairB p T ^ (p - 1) := by
    apply (mul_right_cancel₀ hb.ne')
    simp only [sub_mul, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
    nlinarith only [hbpred]
  have hnorm : T ^ p * largePairR p r C κ T =
      1 - C * largePairB p T ^ (p - 1) - κ * r * C * T ^ (p - 1) := by
    unfold largePairR
    exact mul_div_cancel₀ _ hP
  have hh := congrArg (fun z : ℝ => T ^ p * z)
    (largePairR_weighted_derivative (r := r) (C := C) (κ := κ) hp hT hT1)
  have he : T ^ p * ((p - 1) * C * ((largePairB p T)⁻¹ - κ * r / T)) =
      (p - 1) * C * (T ^ p * (largePairB p T)⁻¹ - κ * r * T ^ (p - 1)) := by
    rw [hTP]
    field_simp [hT.ne']
    <;> ring
  rw [he, hbase] at hh
  have hh' : p * (T ^ p * largePairR p r C κ T) +
      T ^ p * (T * deriv (largePairR p r C κ) T) =
      (p - 1) * C * ((largePairB p T)⁻¹ - largePairB p T ^ (p - 1) -
        κ * r * T ^ (p - 1)) := by nlinarith only [hh]
  rw [hnorm] at hh'
  nlinarith only [hh']

/-- The forward response is nondecreasing under its original reference and Q guard. -/
theorem largePairH_deriv_nonneg {p r C Q T : ℝ}
    (hp : 2 ≤ p) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p))
    (hT : 0 < T) (hT1 : T < 1) (hQT : Q ≤ T)
    (hguard : 2 * r ≤ C ^ (p - 1) * Q) :
    0 ≤ deriv (largePairH p r C) T := by
  have hp0 : 0 < p := by linarith
  have hs : 0 ≤ p - 1 := by linarith
  have hpow := Real.rpow_nonneg hr (p - 1)
  have hbase := mul_le_mul_of_nonneg_left
    (forward_base_tangent hp (largePairB_pos hp0 hT hT1)) (Real.rpow_nonneg hC (p - 1))
  have hTguard : 2 * r ≤ C ^ (p - 1) * T :=
    hguard.trans (mul_le_mul_of_nonneg_left hQT (Real.rpow_nonneg hC _))
  have hterm := mul_le_mul_of_nonneg_left hTguard (mul_nonneg hs hpow)
  have hprev : r ^ (p - 1) * r = r ^ p := by
    rw [← Real.rpow_add_one' hr (show p - 1 + 1 ≠ 0 by linarith)]
    congr 1
    ring
  have hreserve := largePair_reference_tangent (j := p - 1) hp0 hr hs (by linarith)
  rw [← hCeq] at hreserve
  have hterm' : 2 * (p - 1) * r ^ p ≤
      C ^ (p - 1) * (p - 1) * r ^ (p - 1) * T := by
    calc
      _ = ((p - 1) * r ^ (p - 1)) * (2 * r) := by rw [← hprev]; ring
      _ ≤ ((p - 1) * r ^ (p - 1)) * (C ^ (p - 1) * T) := hterm
      _ = _ := by ring
  have hnum := forward_derivative_numerator (r := r) (C := C) hp0 hr hT hT1
  have hpos : 0 < T ^ p * T := mul_pos (Real.rpow_pos_of_pos hT p) hT
  have hprod : 0 ≤ (T ^ p * T) * deriv (largePairH p r C) T := by
    nlinarith only [hbase, hterm', hreserve, hnum]
  exact nonneg_of_mul_nonneg_right hprod hpos

/-- The reverse response is nondecreasing under its original reference and Q guard. -/
theorem largePairR_deriv_nonneg {p r C κ Q T : ℝ}
    (hp : 2 ≤ p) (hr : 0 ≤ r) (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p))
    (hQ : 0 ≤ Q) (hT : 0 < T) (hT1 : T < 1) (hQT : Q ≤ T)
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * Q ^ (p - 1)) :
    0 ≤ deriv (largePairR p r C κ) T := by
  have hp0 : 0 < p := by linarith
  have hs : 0 ≤ p - 1 := by linarith
  have hbase := mul_le_mul_of_nonneg_left
    (reverse_base_tangent hp (largePairB_pos hp0 hT hT1)) hC
  have hpower := Real.rpow_le_rpow hQ hQT hs
  have hTguard : 2 * r ^ (p - 1) ≤ κ * C * T ^ (p - 1) :=
    hguard.trans (mul_le_mul_of_nonneg_left hpower (mul_nonneg hκ hC))
  have hterm := mul_le_mul_of_nonneg_left hTguard hr
  have hprev : r ^ (p - 1) * r = r ^ p := by
    rw [← Real.rpow_add_one' hr (show p - 1 + 1 ≠ 0 by linarith)]
    congr 1
    ring
  have hreserve := largePair_reference_tangent (j := 1) hp0 hr (by norm_num) (by linarith)
  rw [Real.rpow_one, ← hCeq] at hreserve
  have hnum := reverse_derivative_numerator (r := r) (C := C) (κ := κ) hp0 hT hT1
  have hpos : 0 < T ^ p * T := mul_pos (Real.rpow_pos_of_pos hT p) hT
  have hprod : 0 ≤ (T ^ p * T) * deriv (largePairR p r C κ) T := by
    nlinarith only [hbase, hterm, hprev, hreserve, hnum]
  exact nonneg_of_mul_nonneg_right hprod hpos

end HlawkaSchatten.AboveExponent
