/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Calculus.Hessian

/-! # The complementary coordinate in the large-pair chart

Every derivative below is on the actual positive-base domain 0<T<1.
The exponent is fixed; the endpoints Q and V lie strictly inside it.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus

noncomputable def largePairB (p T : ℝ) : ℝ := (1 - T ^ p) ^ (1 / p)

private theorem largePair_base_pos {p T : ℝ} (hp : 0 < p)
    (hT : 0 < T) (hT1 : T < 1) : 0 < 1 - T ^ p := by
  exact sub_pos.mpr (Real.rpow_lt_one hT.le hT1 hp)

theorem largePairB_pos {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    0 < largePairB p T := Real.rpow_pos_of_pos (largePair_base_pos hp hT hT1) _

theorem largePairB_rpow {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    largePairB p T ^ p = 1 - T ^ p := by
  rw [largePairB, ← Real.rpow_mul (largePair_base_pos hp hT hT1).le,
    one_div_mul_cancel hp.ne', Real.rpow_one]

theorem hasDerivAt_largePairB {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    HasDerivAt (largePairB p)
      (-T ^ (p - 1) * (1 - T ^ p) ^ (1 / p - 1)) T := by
  have h := ((hasDerivAt_const T (1 : ℝ)).sub
    ((hasDerivAt_id T).rpow_const (p := p) (Or.inl hT.ne'))).rpow_const
      (p := 1 / p) (Or.inl (largePair_base_pos hp hT hT1).ne')
  dsimp only [Pi.sub_apply, id_eq] at h
  convert! h using 1
  field_simp [hp.ne']
  <;> ring

/-- Logarithmic differentiation retains the exact factor a=T^p/(1-T^p). -/
theorem largePairB_log_derivative {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    T * deriv (largePairB p) T = -(T ^ p / (1 - T ^ p)) * largePairB p T := by
  have hb := largePair_base_pos hp hT hT1
  have hbpow : (1 - T ^ p) ^ (1 / p - 1) = largePairB p T / (1 - T ^ p) := by
    rw [Real.rpow_sub hb, Real.rpow_one]
    rfl
  have hTpow : T * T ^ (p - 1) = T ^ p := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    congr 1
    ring
  rw [(hasDerivAt_largePairB hp hT hT1).deriv, hbpow]
  calc
    T * (-T ^ (p - 1) * (largePairB p T / (1 - T ^ p))) =
        -(T * T ^ (p - 1)) * (largePairB p T / (1 - T ^ p)) := by ring
    _ = _ := by rw [hTpow]; ring

end HlawkaSchatten.AboveExponent
