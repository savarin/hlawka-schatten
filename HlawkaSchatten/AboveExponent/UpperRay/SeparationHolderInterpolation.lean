/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationOppositeConvex
public import HlawkaSchatten.AboveExponent.UpperRay.Q3HReciprocalParameters
/-! # Original Q4 conjugate-exponent Holder bound on the whole closed upper ray -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

theorem separation_two_entry_holder {s a b x y : ℝ} (hs : 1 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * x + b * y ≤ (x ^ s + y ^ s) ^ (1 / s) *
      lpNorm (s / (s - 1)) (![a, b] : Fin 2 → ℝ) := by
  have hpq : Real.HolderConjugate s (s / (s - 1)) := .conjExponent hs
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := (![x, y] : Fin 2 → ℝ)) (g := (![a, b] : Fin 2 → ℝ)) hpq
    (by
      intro i hi
      fin_cases i
      · exact hx
      · exact hy)
    (by
      intro i hi
      fin_cases i
      · exact ha
      · exact hb)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, lpNorm, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
    mul_comm] using h

theorem separation_holder_first_factor {p t A : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hA : (1361 / 1000 : ℝ) ≤ A) :
    ((1 + t ^ (p - 1)) / A) ^ (1 / (p - 1)) ≤
      ((((1 + t ^ (13 / 4 : ℝ)) / (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ)) ^
        ((13 / 4 : ℝ) / (p - 1))) := by
  have hs : 0 < p - 1 := by linarith only [hp]
  have hA0 : 0 < A := by linarith only [hA]
  have htPow := Real.rpow_le_rpow_of_exponent_ge' ht0 ht1
    (by norm_num : (0 : ℝ) ≤ 13 / 4) (by linarith only [hp] : (13 / 4 : ℝ) ≤ p - 1)
  have hnum : 1 + t ^ (p - 1) ≤ 1 + t ^ (13 / 4 : ℝ) := add_le_add le_rfl htPow
  have hbase := (div_le_div_of_nonneg_right hnum hA0.le).trans
    (div_le_div_of_nonneg_left
      (by positivity : (0 : ℝ) ≤ 1 + t ^ (13 / 4 : ℝ))
      (by norm_num : (0 : ℝ) < 1361 / 1000) hA)
  have hr := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (1 + t ^ (p - 1)) / A)
    hbase (one_div_nonneg.mpr hs.le)
  have he : (4 / 13 : ℝ) * ((13 / 4 : ℝ) / (p - 1)) = 1 / (p - 1) := by ring
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤
    (1 + t ^ (13 / 4 : ℝ)) / (1361 / 1000 : ℝ)), he]
  exact hr

theorem separation_holder_interpolated {p t z A : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z) (hA : (1361 / 1000 : ℝ) ≤ A) :
    (((1 + t ^ (p - 1)) / A) ^ (1 / (p - 1))) *
      lpNorm ((p - 1) / (p - 2)) (![1, z] : Fin 2 → ℝ) / (1 + z) ≤
        1 - (13 / 4 : ℝ) / (p - 1) +
          ((13 / 4 : ℝ) / (p - 1)) * separationHolderU0 t z := by
  let H := (13 / 4 : ℝ) / (p - 1)
  let c := 1 + z
  let N := lpNorm (13 / 9 : ℝ) (![1, z] : Fin 2 → ℝ)
  let B := ((1 + t ^ (13 / 4 : ℝ)) / (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ)
  have hH := upper_ray_H_parameters hp
  have hpar := separation_conjugate_parameters hp
  have hc : 0 < c := by dsimp only [c]; linarith only [hz]
  have hN : 0 ≤ N := lpNorm_nonneg _ _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hn1 : lpNorm 1 (![1, z] : Fin 2 → ℝ) = c := by
    simp [lpNorm, Fin.sum_univ_two, abs_of_nonneg hz, c]
  have hNdef : N = (1 + z ^ (13 / 9 : ℝ)) ^ (9 / 13 : ℝ) := by
    simp [N, lpNorm, Fin.sum_univ_two, abs_of_nonneg hz]
  have hn := separation_norm_interpolate (![1, z] : Fin 2 → ℝ)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 13 / 9)
    (zero_lt_one.trans hpar.1) (sub_nonneg.mpr hH.2) hH.1.le
    (by ring : (1 - H) + H = 1) (by simpa only [div_one] using hpar.2)
  rw [hn1] at hn
  have hf := separation_holder_first_factor hp ht0 ht1 hA
  have hm := mul_le_mul hf hn (lpNorm_nonneg _ _) (Real.rpow_nonneg hB H)
  have hd := div_le_div_of_nonneg_right hm hc.le
  have hU : separationHolderU0 t z = B * N / c := by
    rw [hNdef]
    rfl
  have he : B ^ H * (c ^ (1 - H) * N ^ H) / c = (separationHolderU0 t z) ^ H := by
    rw [hU, Real.div_rpow (mul_nonneg hB hN) hc.le, Real.mul_rpow hB hN,
      Real.rpow_sub hc, Real.rpow_one]
    simp only [div_eq_mul_inv]
    field_simp [(Real.rpow_pos_of_pos hc H).ne']
  have hU0 := separation_holder_nonneg ht0 hz
  have hg := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hH.2) hH.1.le
    (by norm_num : (0 : ℝ) ≤ 1) hU0 (by ring : (1 - H) + H = 1)
  simp only [Real.one_rpow, one_mul, mul_one] at hg
  exact hd.trans (he.le.trans hg)

end HlawkaSchatten.AboveExponent.UpperRay
