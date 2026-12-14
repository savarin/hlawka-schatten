/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.SmallPairChart
public import HlawkaSchatten.AboveExponent.Comparison.SmallPairPhysical

/-! # Original small-pair guard and actual own-length physical product bound -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

noncomputable def smallPairCoefficient (p r C Q : ℝ) : ℝ :=
  let b0 := largePairB p Q
  let q := Q/b0
  ((if p ≤ 17/5 then (1 : ℝ) else 17/14)*
    max ((7/4 : ℝ)*(p-1)^2*r^(p-2)/p)
      (if p ≤ 3 then (p-1)/2*((2*r+q)/3)^(p-2)
        else (p-1)/6*(2*r^(p-2)+q^(p-2))))/(C*b0^(2*p-1))

theorem small_pair_reference_domain {p Q r : ℝ} (hp : 0 < p) (hQ : 0 < Q) (hQ1 : Q < 1)
    (hr : 0 ≤ r) (hguard : (2 : ℝ)^(1/p)*r ≤ Q/largePairB p Q) :
    1+powerSum p (fun _j : Fin 2 => r) ≤ (largePairB p Q)^(-p) := by
  let b0 := largePairB p Q
  have hb0 : 0 < b0 := largePairB_pos hp hQ hQ1
  have hbp : b0^p = 1-Q^p := largePairB_rpow hp hQ hQ1
  have hk : 0 < (2 : ℝ)^(1/p) := Real.rpow_pos_of_pos (by norm_num) _
  have hkp : ((2 : ℝ)^(1/p))^p = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (1/p)*p = (1 : ℝ) by field_simp [hp.ne'], Real.rpow_one]
  have hpowers := Real.rpow_le_rpow (mul_nonneg hk.le hr) hguard hp.le
  rw [Real.mul_rpow hk.le hr, hkp, Real.div_rpow hQ.le hb0.le] at hpowers
  have hreserve : 1+Q^p/b0^p = b0^(-p) := by
    rw [Real.rpow_neg hb0.le]
    field_simp [(Real.rpow_pos_of_pos hb0 p).ne']
    nlinarith only [hbp]
  change 1+powerSum p (fun _j : Fin 2 => r) ≤ b0^(-p)
  rw [← hreserve]
  simp only [powerSum, Fin.sum_univ_two, abs_of_nonneg hr]
  linarith only [hpowers]

theorem normSupportDefect_unit_small_pair_sq_le {p Q r C n m : ℝ}
    (hp : 2 < p) (hpU : p ≤ 17/4) (hQ : 0 < Q) (hQ1 : Q < 1) (hr : 0 ≤ r)
    (hC : 0 < C) (hn : 0 < n) (hm : 0 < m)
    (v : Fin 3 → ℝ) (hv : powerSum p v = 1) (hb : 0 < v 0) (hTQ : pairOffNorm p v ≤ Q)
    (hguard : (2 : ℝ)^(1/p)*r ≤ Q/largePairB p Q) :
    normSupportDefect p (n • v) (m • largePairReference r C)^2 ≤
      (smallPairCoefficient p r C Q/m)*normSupportDefect p (m • largePairReference r C) (n • v)*
        ((n*(v 1-r*v 0))^2+(n*(v 2-r*v 0))^2) := by
  have hp0 : 0 < p := by linarith only [hp]
  let b0 := largePairB p Q
  let x : Fin 2 → ℝ := ![v 1/v 0, v 2/v 0]
  let D := (if p ≤ 17/5 then (1 : ℝ) else 17/14)*
    max ((7/4 : ℝ)*(p-1)^2*r^(p-2)/p)
      (if p ≤ 3 then (p-1)/2*((2*r+Q/b0)/3)^(p-2)
        else (p-1)/6*(2*r^(p-2)+(Q/b0)^(p-2)))
  have hc := unit_pair_small_chart hp0 hQ hQ1 v hv hb hTQ
  have hreference := small_pair_reference_domain hp0 hQ hQ1 hr hguard
  have hs := normSupportDefect_small_pair_sq_le hp hpU (mul_pos hn hb) (mul_pos hm hC) hc.1
    hr (div_nonneg hQ.le hc.1.le) x hc.2.2.1 hc.2.2.2 hreference
  have hvec : n • v = (n*v 0) • (![1,x 0,x 1] : Fin 3 → ℝ) := by
    ext j
    fin_cases j <;> simp [x, Pi.smul_apply, smul_eq_mul] <;> field_simp [hb.ne']
  have href : m • largePairReference r C = (m*C) • (![1,r,r] : Fin 3 → ℝ) := by
    ext j
    fin_cases j <;> simp [largePairReference, Pi.smul_apply, smul_eq_mul] <;> ring
  dsimp only at hs
  rw [← hvec, ← href] at hs
  have he : (∑ j : Fin 2, ((n*v 0)*(x j-r))^2) =
      (n*(v 1-r*v 0))^2+(n*(v 2-r*v 0))^2 := by
    simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hb.ne']
    <;> ring
  rw [he] at hs
  have hcoef : D/((m*C)*b0^(2*p-1)) = smallPairCoefficient p r C Q/m := by
    dsimp only [smallPairCoefficient, D, b0]
    field_simp [hm.ne', hC.ne', (Real.rpow_pos_of_pos hc.1 (2*p-1)).ne']
    <;> ring
  rw [hcoef] at hs
  exact hs

end HlawkaSchatten.AboveExponent
