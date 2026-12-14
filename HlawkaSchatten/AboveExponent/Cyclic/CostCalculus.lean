/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Cyclic.CostValues
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Exact cyclic cost derivatives

Both derivatives retain signed coordinates at one and two. The positive
cyclic parameter is required because the main cyclicA uses t^p, not |t|^p.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology

private theorem gradient_euler {p : ℝ} (hp : 0 < p) (t : ℝ) :
    powerGradient p t * t = |t| ^ p := by
  have h := powerGradient_mul_self hp t
  unfold powerPotential at h
  calc
    _ = p * (|t| ^ p / p) := h
    _ = |t| ^ p := by field_simp

private theorem gradient_positive {p t : ℝ} (ht : 0 < t) :
    powerGradient p t = t ^ (p - 1) := by
  unfold powerGradient
  rw [abs_of_pos ht, ← Real.rpow_add_one ht.ne']
  congr 1
  ring

private theorem root_power_inv {u p : ℝ} (hu : 0 < u) (hp : 0 < p) (k : ℝ) :
    u ^ (1 / p - k) = 1 / (u ^ (1 / p)) ^ (k * p - 1) := by
  conv_rhs => rw [one_div]
  rw [← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
  congr 1
  field_simp [hp.ne']
  ring

private theorem weighted_root_deriv {p : ℝ} (hp : 2 < p)
    {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (t : ℝ) :
    HasDerivAt (fun z : ℝ => (c + b * |z| ^ p) ^ (1 / p))
      (b * powerGradient p t * (c + b * |t| ^ p) ^ (1 / p - 1)) t := by
  have hp0 : 0 < p := by linarith
  have hbase : 0 < c + b * |t| ^ p := add_pos_of_pos_of_nonneg hc
    (mul_nonneg hb (Real.rpow_nonneg (abs_nonneg t) p))
  have h := (((hasDerivAt_abs_rpow t (by linarith : 1 < p)).const_mul b).const_add c).rpow_const (p := 1 / p) (Or.inl hbase.ne')
  convert! h using 1
  unfold powerGradient
  field_simp [hp0.ne']

private theorem weighted_slope_deriv {p : ℝ} (hp : 2 < p)
    {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (t : ℝ) :
    HasDerivAt
      (fun z : ℝ => b * powerGradient p z * (c + b * |z| ^ p) ^ (1 / p - 1))
      (b * c * (p - 1) * |t| ^ (p - 2) *
        (c + b * |t| ^ p) ^ (1 / p - 2)) t := by
  have hp0 : 0 < p := by linarith
  have hbase : 0 < c + b * |t| ^ p := add_pos_of_pos_of_nonneg hc
    (mul_nonneg hb (Real.rpow_nonneg (abs_nonneg t) p))
  have hd : HasDerivAt (powerGradient p) ((p - 1) * |t| ^ (p - 2)) t :=
    hasDerivAt_signedPowerSlope hp t
  have hbaseD := ((hasDerivAt_abs_rpow t (by linarith : 1 < p)).const_mul b).const_add c
  have h := (hd.const_mul b).mul
    (hbaseD.rpow_const (p := 1 / p - 1) (Or.inl hbase.ne'))
  have hstep : (c + b * |t| ^ p) ^ (1 / p - 1) =
      (c + b * |t| ^ p) ^ (1 / p - 2) * (c + b * |t| ^ p) := by
    rw [← Real.rpow_add_one hbase.ne']
    congr 1
    ring
  have hsq : powerGradient p t ^ 2 = |t| ^ (p - 2) * |t| ^ p := by
    calc
      _ = |t| ^ (p - 2) * (powerGradient p t * t) := by unfold powerGradient; ring
      _ = _ := by rw [gradient_euler hp0]
  convert! h using 1
  rw [show 1 / p - 1 - 1 = 1 / p - 2 by ring, hstep]
  have he : (b * ((p - 1) * |t| ^ (p - 2))) *
        ((c + b * |t| ^ p) ^ (1 / p - 2) * (c + b * |t| ^ p)) +
      (b * powerGradient p t) *
        ((b * (p * |t| ^ (p - 2) * t)) * (1 / p - 1) *
          (c + b * |t| ^ p) ^ (1 / p - 2)) =
      b * c * (p - 1) * |t| ^ (p - 2) * (c + b * |t| ^ p) ^ (1 / p - 2) := by
    calc
      _ = b * (p - 1) * (c + b * |t| ^ p) ^ (1 / p - 2) *
          (|t| ^ (p - 2) * (c + b * |t| ^ p) - b * powerGradient p t ^ 2) := by
        unfold powerGradient
        field_simp [hp0.ne']
        ring
      _ = _ := by rw [hsq]; ring
  exact he.symm

private theorem a_slope_eq {p z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    z ^ (p - 1) / cyclicA p z ^ (p - 1) =
      1 * powerGradient p z * (2 + 1 * |z| ^ p) ^ (1 / p - 1) := by
  rw [root_power_inv (by positivity) hp 1, gradient_positive hz]
  simp only [one_mul, abs_of_pos hz, div_eq_mul_inv]
  congr 1
  simp [cyclicA, add_comm]

private theorem b_slope_eq {p : ℝ} (hp : 0 < p) (z : ℝ) :
    2 * powerGradient p (1 - z) / cyclicB p z ^ (p - 1) =
      2 * powerGradient p (1 - z) *
        ((2 : ℝ) ^ p + 2 * |1 - z| ^ p) ^ (1 / p - 1) := by
  rw [root_power_inv (by positivity) hp 1]
  simp only [one_mul, div_eq_mul_inv]
  congr 1
  simp [cyclicB, add_comm]

private theorem a_deriv {p : ℝ} (hp : 2 < p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cyclicA p) (t ^ (p - 1) / cyclicA p t ^ (p - 1)) t := by
  have hd := weighted_root_deriv hp (c := 2) (b := 1) (by norm_num) (by norm_num) t
  have he : cyclicA p =ᶠ[𝓝 t] (fun z : ℝ => (2 + 1 * |z| ^ p) ^ (1 / p)) := by
    filter_upwards [eventually_gt_nhds ht] with z hz
    simp [cyclicA, abs_of_pos hz, add_comm]
  rw [← a_slope_eq (by linarith) ht] at hd
  exact hd.congr_of_eventuallyEq he

private theorem a_slope_deriv {p : ℝ} (hp : 2 < p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z : ℝ => z ^ (p - 1) / cyclicA p z ^ (p - 1))
      (2 * (p - 1) * t ^ (p - 2) / cyclicA p t ^ (2 * p - 1)) t := by
  have hp0 : 0 < p := by linarith
  have hd := weighted_slope_deriv hp (c := 2) (b := 1) (by norm_num) (by norm_num) t
  have he : (fun z : ℝ => z ^ (p - 1) / cyclicA p z ^ (p - 1)) =ᶠ[𝓝 t]
      (fun z : ℝ => 1 * powerGradient p z * (2 + 1 * |z| ^ p) ^ (1 / p - 1)) := by
    filter_upwards [eventually_gt_nhds ht] with z hz
    exact a_slope_eq hp0 hz
  have hd' := hd.congr_of_eventuallyEq he
  convert! hd' using 1
  rw [root_power_inv (by positivity) hp0 2]
  simp only [one_mul, abs_of_pos ht]
  simp only [cyclicA, add_comm, div_eq_mul_inv]
  ring

private theorem b_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (cyclicB p)
      (-(2 * powerGradient p (1 - t) / cyclicB p t ^ (p - 1))) t := by
  have hd := (weighted_root_deriv hp (c := (2 : ℝ) ^ p) (b := 2)
    (by positivity) (by norm_num) (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
  convert! hd using 1
  · funext z
    simp only [Function.comp_def, cyclicB]
    congr 1
    ring
  · rw [b_slope_eq (by linarith)]
    ring

private theorem b_slope_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun z : ℝ => 2 * powerGradient p (1 - z) / cyclicB p z ^ (p - 1))
      (-(2 * (2 : ℝ) ^ p * (p - 1) * |1 - t| ^ (p - 2) /
        cyclicB p t ^ (2 * p - 1))) t := by
  have hp0 : 0 < p := by linarith
  have hd := (weighted_slope_deriv hp (c := (2 : ℝ) ^ p) (b := 2)
    (by positivity) (by norm_num) (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
  have he : (fun z : ℝ => 2 * powerGradient p (1 - z) / cyclicB p z ^ (p - 1)) =
      (fun z : ℝ => 2 * powerGradient p (1 - z) *
        ((2 : ℝ) ^ p + 2 * |1 - z| ^ p) ^ (1 / p - 1)) :=
    funext (b_slope_eq hp0)
  rw [he]
  convert! hd using 1
  rw [root_power_inv (by positivity) hp0 2]
  simp only [cyclicB, add_comm, div_eq_mul_inv]
  ring

theorem hasDerivAt_cyclicCostPerInput {p : ℝ} (hp : 2 < p) (ell : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cyclicCostPerInput p ell) (cyclicCostSlope p ell t) t := by
  have hl := (((hasDerivAt_id t).const_sub 2).const_mul (ell * (3 : ℝ) ^ (1 / p))).div_const 3
  have hd := (((a_deriv hp ht).const_mul (2 - ell)).add hl).sub (b_deriv hp t)
  convert! hd using 1
  unfold cyclicCostSlope
  ring

theorem hasDerivAt_cyclicCostSlope {p : ℝ} (hp : 2 < p) (ell : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cyclicCostSlope p ell) (cyclicCostCurvature p ell t) t := by
  have hd := (((a_slope_deriv hp ht).const_mul (2 - ell)).sub_const
    (ell * (3 : ℝ) ^ (1 / p) / 3)).add (b_slope_deriv hp t)
  convert! hd using 1
  · funext z
    simp only [cyclicCostSlope, Pi.add_apply]
    ring
  · unfold cyclicCostCurvature
    ring

end HlawkaSchatten.AboveExponent
