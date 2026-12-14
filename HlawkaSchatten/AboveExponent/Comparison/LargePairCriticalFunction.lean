/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairActualRepair
public import HlawkaSchatten.AboveExponent.Comparison.LargePairSmoothness
public import HlawkaSchatten.AboveExponent.Comparison.LargePairLDifferential
public import HlawkaSchatten.AboveExponent.Comparison.LargePairMDifferential
public import HlawkaSchatten.AboveExponent.Comparison.LargePairNDifferential
public import HlawkaSchatten.AboveExponent.Comparison.LargePairCritical

/-! # Positive critical derivative of the actual large-pair logarithmic slope

The actual functions supply all derivatives and signs. The scalar
square completion and high-L repair are applied with those same values.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def largePairF (p r C κ T : ℝ) : ℝ :=
  p - 2 + 2 * largePairN p r C T - largePairM p r C κ T - 2 * largePairL p r κ T

private theorem hasDerivAt_F {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hH : largePairH p r C T ≠ 0) (hR : largePairR p r C κ T ≠ 0)
    (hd : largePairD p r κ T ≠ 0) :
    HasDerivAt (largePairF p r C κ)
      (2 * deriv (largePairN p r C) T - deriv (largePairM p r C κ) T -
        2 * deriv (largePairL p r κ) T) T := by
  have hn := (differentiableAt_largePairN hp hT hT1 hH).hasDerivAt
  have hm := (differentiableAt_largePairM hp hT hT1 hR).hasDerivAt
  have hl := (differentiableAt_largePairL hp hT hT1 hd).hasDerivAt
  have hh := (((hasDerivAt_const T (p - 2)).add (hn.const_mul 2)).sub hm).sub (hl.const_mul 2)
  convert! hh using 1 <;> simp [largePairF] <;> ring

/-- The original F differential is paid for the actual response functions. -/
theorem largePairF_differential {p r C κ T : ℝ}
    (hp : 1 < p) (hr : 0 < r) (hT : 0 < T) (hT1 : T < 1)
    (hH : largePairH p r C T ≠ 0) (hR : largePairR p r C κ T ≠ 0)
    (hd : 0 < largePairD p r κ T) (hν : largePairV p r T ^ (p - 1) ≠ 1) :
    T * deriv (largePairF p r C κ) T =
      2 * (p + largePairN p r C T) *
        ((p - 1) * (T ^ p / (1 - T ^ p)) +
          (p - 1) * (1 + T ^ p / (1 - T ^ p)) * largePairV p r T ^ (p - 1) /
            (1 - largePairV p r T ^ (p - 1)) - largePairN p r C T) -
      (p + largePairM p r C κ T) *
        (T ^ p / (1 - T ^ p) + largePairL p r κ T - largePairM p r C κ T) -
      2 * largePairL p r κ T *
        ((p - 1) * (T ^ p / (1 - T ^ p)) - 1 - largePairL p r κ T) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hn := largePairN_differential (C := C) hp hr hT hT1 hH hν
  have hm := largePairM_differential (C := C) hp0 hT hT1 hd hR
  have hl := largePairL_differential hp0 hT hT1 hd
  have hh := hasDerivAt_F hp0 hT hT1 hH hR hd.ne'
  rw [hh.deriv]
  calc
    _ = 2 * (T * deriv (largePairN p r C) T) -
        T * deriv (largePairM p r C κ) T - 2 * (T * deriv (largePairL p r κ) T) := by ring
    _ = _ := by rw [hn, hm, hl]; ring

/-- Every zero of the actual logarithmic slope has positive derivative under the original guards. -/
theorem largePairF_deriv_pos_of_zero {p r C κ Q T : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hQ : 0 ≤ Q) (hT : 0 < T) (hT1 : T < 1) (hQT : Q ≤ T)
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * Q ^ (p - 1))
    (hH : 0 < largePairH p r C T) (hR : 0 < largePairR p r C κ T)
    (hd : 0 < largePairD p r κ T)
    (hLU : largePairL p r κ T ≤ 11 * (p - 2) / 20)
    (hzero : largePairF p r C κ T = 0) :
    0 < T * deriv (largePairF p r C κ) T := by
  have hp0 : 0 < p := by linarith only [hp]
  have hκ : 0 < κ := by rw [hκeq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 ≤ C := by
    rw [hCeq]
    exact (Real.rpow_pos_of_pos (by positivity) _).le
  have hb := largePairB_pos hp0 hT hT1
  have hL0 : 0 ≤ largePairL p r κ T := by
    unfold largePairL
    exact div_nonneg (mul_nonneg hκ.le hr.le)
      (mul_pos (mul_pos hT (Real.rpow_pos_of_pos hb _)) hd).le
  have hderiv := largePairR_deriv_nonneg (p := p) (r := r) (C := C) (κ := κ) (Q := Q)
    (by linarith only [hp]) hr.le hC hκ.le hCeq hQ hT hT1 hQT hguard
  have hM0 : 0 ≤ largePairM p r C κ T := by
    unfold largePairM
    exact div_nonneg (mul_nonneg hT.le hderiv) hR.le
  have htp : T ^ p < 1 := Real.rpow_lt_one hT.le hT1 hp0
  have ha : 0 ≤ T ^ p / (1 - T ^ p) :=
    div_nonneg (Real.rpow_nonneg hT.le _) (sub_pos.mpr htp).le
  have hv0 : 0 ≤ largePairV p r T := by
    unfold largePairV
    exact div_nonneg (mul_nonneg hb.le hr.le) hT.le
  have hκ1 : 1 ≤ κ := by
    have hh := (largePair_kappa_eta_bounds hp hpU).1
    rw [← hκeq] at hh
    linarith only [hh]
  have hv1 : largePairV p r T < 1 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hκ1) hv0
    have hkv : κ * largePairV p r T < 1 := by
      dsimp only [largePairD] at hd
      linarith only [hd]
    nlinarith only [hmul, hkv]
  have hν : largePairV p r T ^ (p - 1) < 1 :=
    Real.rpow_lt_one hv0 hv1 (by linarith only [hp])
  let y : ℝ := (1 + T ^ p / (1 - T ^ p)) * largePairV p r T ^ (p - 1) /
    (1 - largePairV p r T ^ (p - 1))
  have hy : 0 ≤ y := by
    exact div_nonneg (mul_nonneg (by linarith only [ha]) (Real.rpow_nonneg hv0 _))
      (sub_pos.mpr hν).le
  have hrepair : 4 * (p - 2) / 9 ≤ largePairL p r κ T →
      (122 / 85 : ℝ) * largePairL p r κ T * (1 - (p - 2) * (T ^ p / (1 - T ^ p))) ≤
        (p - 2 + 4 + largePairM p r C κ T + 2 * largePairL p r κ T) * (p - 2 + 1) * y := by
    intro hlarge
    have hh := largePair_actual_highL_repair hp hpU hr.le hCeq hκeq hQ hT hT1 hQT
      hguard hR hd hlarge hLU
    convert! hh using 1 <;> dsimp only [y] <;> ring
  have hpos := largePair_critical_positive (β := p - 2)
    (M := largePairM p r C κ T) (L := largePairL p r κ T)
    (a := T ^ p / (1 - T ^ p)) (y := y)
    (by linarith only [hp]) (by linarith only [hpU]) hM0 hL0 hLU ha hy hrepair
  have hcritical : 2 * largePairN p r C T =
      largePairM p r C κ T + 2 * largePairL p r κ T - (p - 2) := by
    dsimp only [largePairF] at hzero
    linarith only [hzero]
  have hexpand := largePair_critical_expansion (a := T ^ p / (1 - T ^ p)) (y := y) hcritical
  have hdiff := largePairF_differential (C := C) (κ := κ)
    (by linarith only [hp]) hr hT hT1 hH.ne' hR.ne' hd (ne_of_lt hν)
  dsimp only [y] at hpos hexpand
  simp only [div_eq_mul_inv] at hpos hexpand hdiff
  nlinarith only [hpos, hexpand, hdiff]

end HlawkaSchatten.AboveExponent
