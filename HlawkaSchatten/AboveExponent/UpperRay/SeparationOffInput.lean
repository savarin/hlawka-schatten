/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationHeadPower
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationNegativeReserve
/-! # Original Q4 actual off-input floor, with every sign and stationarity branch discharged -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks

theorem separation_off_power_anchor : (29 / 100 : ℝ) ^ (13 / 4 : ℝ) ≤ (19 / 1000 : ℝ) := by
  have h := (RationalPower.natRat_rpow_le_iff
    (a := 29) (b := 100) (c := 19) (d := 1000) (m := 13) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  convert! h using 1 <;> norm_num

private theorem grad_pos_eq {p x : ℝ} (hx : 0 < x) : powerGradient p x = x ^ (p - 1) := by
  rw [powerGradient_eq_signedPower]
  simp only [signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]

theorem separation_actual_off_input {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (X : SharpTriple p) (hw : ∀ m, 0 < stationarityTotal X.inputs m)
    (hhead : ∀ m, (3 : ℝ) ^ (-(1 / p)) ≤ X.pairUnit m m)
    (hoff : ∀ i m, i ≠ m → |X.pairUnit i m| < (69 / 100 : ℝ))
    (i m : Fin 3) (him : i ≠ m) :
    (29 / 100 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) < X.inputUnit i m ∧
      (29 / 100 : ℝ) < X.inputUnit i m := by
  have hs0 : 0 < p - 1 := by linarith only [hp]
  let ell := sharpReciprocal p
  let A := 2 - ell
  let R := (29 / 100 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1))
  have hpar := sharp_upper_ray_reciprocal hp
  have hA : 0 < A := by dsimp only [A, ell]; linarith only [hpar.2.2.2]
  have hell : ell ≤ (639 / 1000 : ℝ) := hpar.2.1.trans hpar.2.2.1.le
  have hmc : 0 < X.pairUnit m m :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).trans_le (hhead m)
  have hC := separation_actual_head_power hp X m hmc
    (fun j hj => (hoff m j (Ne.symm hj)).le)
  have hc : ∃ k : Fin 3, k ≠ m ∧ k ≠ i ∧
      ((projectionNext i = m ∧ projectionPrev i = k) ∨
        (projectionNext i = k ∧ projectionPrev i = m)) := by
    fin_cases i <;> fin_cases m <;> first | exact (him rfl).elim | decide
  obtain ⟨k, hkm, hki, hcases⟩ := hc
  have hreserve := separation_actual_total_minus_pair hp X k m (hw m) (hoff k m hkm).le
  have hstat := X.stationarity (upper_ray_above_critical hp) i m
  change A * powerGradient p (X.inputUnit i m) =
    powerGradient p (X.pairUnit (projectionNext i) m) +
      powerGradient p (X.pairUnit (projectionPrev i) m) -
        ell * powerGradient p (stationarityTotal X.inputs m) at hstat
  have hpair : powerGradient p (X.pairUnit (projectionNext i) m) +
      powerGradient p (X.pairUnit (projectionPrev i) m) =
        powerGradient p (X.pairUnit m m) + powerGradient p (X.pairUnit k m) := by
    rcases hcases with ⟨hn, hp⟩ | ⟨hn, hp⟩
    · rw [hn, hp]
    · rw [hn, hp]
      ring
  rw [hpair, grad_pos_eq hmc, grad_pos_eq (hw m)] at hstat
  have hgrad : (133 / 200 : ℝ) - ell < A * powerGradient p (X.inputUnit i m) := by
    change ell * _ - _ ≤ ell at hreserve
    linarith only [hstat, hC, hreserve]
  have hsmall := mul_le_mul_of_nonneg_left separation_off_power_anchor hA.le
  have hmargin : A * (19 / 1000 : ℝ) < (133 / 200 : ℝ) - ell := by
    dsimp only [A]
    linarith only [hell]
  have hstrong : A * (29 / 100 : ℝ) ^ (13 / 4 : ℝ) <
      A * powerGradient p (X.inputUnit i m) := (hsmall.trans_lt hmargin).trans hgrad
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hRpow : R ^ (p - 1) = (29 / 100 : ℝ) ^ (13 / 4 : ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 29 / 100), div_mul_cancel₀ _ hs0.ne']
  have hinput : R < X.inputUnit i m := by
    by_contra hn
    have hm : powerGradient p (X.inputUnit i m) ≤ powerGradient p R := by
      rw [powerGradient_eq_signedPower, powerGradient_eq_signedPower]
      exact (strictMono_signedPower hs0).monotone (le_of_not_gt hn)
    rw [grad_pos_eq hR, hRpow] at hm
    have hbound := mul_le_mul_of_nonneg_left hm hA.le
    linarith only [hstrong, hbound]
  have hH := upper_ray_H_parameters hp
  have hR29 := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 29 / 100) (by norm_num : (29 / 100 : ℝ) ≤ 1) hH.2
  rw [Real.rpow_one] at hR29
  exact ⟨hinput, hR29.trans_lt hinput⟩

end HlawkaSchatten.AboveExponent.UpperRay
