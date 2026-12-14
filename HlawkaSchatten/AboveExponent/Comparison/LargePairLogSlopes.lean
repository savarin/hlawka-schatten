/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairResponse

/-! # Exact logarithmic slope identities for the actual large-pair functions

The slope variables are defined from the actual response derivatives.
No independent jet or derivative premise is introduced.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem quotient_weighted_cancel {p T P Q f df : ℝ}
    (hT : T ≠ 0) (hQ : Q ≠ 0) (hP : P = T * Q) :
    p * (f / P) + T * ((df * P - f * (p * Q)) / P ^ 2) = T * df / P := by
  rw [hP]
  field_simp [hT, hQ]
  <;> ring

private theorem complementary_inverse_power {p T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    (1 - T ^ p) ^ (1 / p - 1) = largePairB p T ^ (1 - p) := by
  have hbase : 0 < 1 - T ^ p := sub_pos.mpr (Real.rpow_lt_one hT.le hT1 hp)
  unfold largePairB
  rw [← Real.rpow_mul hbase.le]
  congr 1
  field_simp [hp.ne']

/-- The forward weighted derivative identity has all differentiations discharged. -/
theorem largePairH_weighted_derivative {p r C T : ℝ}
    (hp : 0 < p) (hr : 0 ≤ r) (hT : 0 < T) (hT1 : T < 1) :
    p * largePairH p r C T + T * deriv (largePairH p r C) T =
      C ^ (p - 1) * (largePairB p T ^ (1 - p) - (r / T) ^ (p - 1)) := by
  have hQ : 0 < T ^ (p - 1) := Real.rpow_pos_of_pos hT _
  have hTP : T ^ p = T * T ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  rw [(hasDerivAt_largePairH hp hT hT1).deriv, largePairH]
  rw [quotient_weighted_cancel hT.ne' hQ.ne' hTP]
  rw [complementary_inverse_power hp hT hT1, Real.div_rpow hr hT.le, hTP]
  field_simp [hT.ne', hQ.ne']
  <;> ring

/-- The reverse weighted derivative identity retains the same actual reference parameters. -/
theorem largePairR_weighted_derivative {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    p * largePairR p r C κ T + T * deriv (largePairR p r C κ) T =
      (p - 1) * C * ((largePairB p T)⁻¹ - κ * r / T) := by
  have hQ : 0 < T ^ (p - 1) := Real.rpow_pos_of_pos hT _
  have hb := largePairB_pos hp hT hT1
  have hTP : T ^ p = T * T ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  have hBT : largePairB p T ^ (1 - p) * largePairB p T ^ (p - 1 - 1) =
      (largePairB p T)⁻¹ := by
    rw [← Real.rpow_add hb]
    convert! Real.rpow_neg_one (largePairB p T) using 1 <;> congr 1 <;> ring
  have hTpred : T * T ^ (p - 1 - 1) = T ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  rw [(hasDerivAt_largePairR hp hT hT1).deriv, largePairR]
  rw [quotient_weighted_cancel hT.ne' hQ.ne' hTP]
  rw [complementary_inverse_power hp hT hT1]
  have he : T *
      (-C * ((-T ^ (p - 1) * largePairB p T ^ (1 - p)) *
          (p - 1) * largePairB p T ^ (p - 1 - 1)) -
        κ * r * C * ((p - 1) * T ^ (p - 1 - 1))) =
      T ^ p * ((p - 1) * C * ((largePairB p T)⁻¹ - κ * r / T)) := by
    calc
      _ = (p - 1) * C *
          (T * T ^ (p - 1) * (largePairB p T ^ (1 - p) *
            largePairB p T ^ (p - 1 - 1)) - κ * r * (T * T ^ (p - 1 - 1))) := by ring
      _ = (p - 1) * C * (T ^ p * (largePairB p T)⁻¹ - κ * r * T ^ (p - 1)) := by
        rw [hBT, hTpred, ← hTP]
      _ = _ := by rw [hTP]; field_simp [hT.ne']
  rw [he]
  exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hT p).ne'

/-- The actual N satisfies the first normalized logarithmic identity. -/
theorem largePairN_identity {p r C T : ℝ}
    (hp : 0 < p) (hr : 0 ≤ r) (hT : 0 < T) (hT1 : T < 1)
    (hH : largePairH p r C T ≠ 0) :
    p + largePairN p r C T =
      C ^ (p - 1) * (largePairB p T ^ (1 - p) - (r / T) ^ (p - 1)) /
        largePairH p r C T := by
  have hh := largePairH_weighted_derivative (r := r) (C := C) hp hr hT hT1
  unfold largePairN
  apply (eq_div_iff hH).2
  field_simp [hH]
  nlinarith only [hh]

/-- The actual M satisfies the second normalized logarithmic identity. -/
theorem largePairM_identity {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hR : largePairR p r C κ T ≠ 0) :
    p + largePairM p r C κ T =
      ((p - 1) * C * ((largePairB p T)⁻¹ - κ * r / T)) / largePairR p r C κ T := by
  have hh := largePairR_weighted_derivative (r := r) (C := C) (κ := κ) hp hT hT1
  unfold largePairM
  apply (eq_div_iff hR).2
  rw [add_mul, div_mul_cancel₀ _ hR]
  exact hh

end HlawkaSchatten.AboveExponent
