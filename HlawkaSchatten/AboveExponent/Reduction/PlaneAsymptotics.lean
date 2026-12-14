/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.PlaneKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Asymptotes of the two-coordinate slice

These exact limits provide the boundary terms in the norm's integral
representation. No convergence rate is assumed.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten Filter
open scoped Topology

theorem planePhi_sub_mul_planeSlope {p : ℝ} (hp : 2 < p) (t : ℝ) :
    planePhi p t - t * planeSlope p t = (1 + |t| ^ p) ^ (1 / p - 1) := by
  have hp0 : 0 < p := by linarith
  let B := 1 + |t| ^ p
  have hB : 0 < B := by dsimp [B]; positivity
  have he : (|t| ^ (p - 2) * t) * t = |t| ^ p := by
    have h := powerGradient_mul_self hp0 t
    unfold powerGradient powerPotential at h
    calc
      _ = p * (|t| ^ p / p) := h
      _ = _ := by field_simp [hp0.ne']
  have hs : B ^ (1 / p) = B ^ (1 / p - 1) * B := by
    rw [← Real.rpow_add_one hB.ne']
    congr 1
    ring
  unfold planePhi planeSlope
  change B ^ (1 / p) - t * ((|t| ^ (p - 2) * t) * B ^ (1 / p - 1)) = _
  rw [hs]
  calc
    _ = B ^ (1 / p - 1) * (B - (|t| ^ (p - 2) * t) * t) := by ring
    _ = _ := by rw [he]; dsimp [B]; ring

private theorem plane_base_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => 1 + |t| ^ p) atTop atTop := by
  have h : Tendsto (fun t : ℝ => 1 + t ^ p) atTop atTop :=
    tendsto_atTop_mono (fun t => by linarith) (tendsto_rpow_atTop hp)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [abs_of_pos ht]

private theorem planeSlope_positive {p t : ℝ} (hp : 2 < p) (ht : 0 < t) :
    planeSlope p t = (1 - (1 + |t| ^ p)⁻¹) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  let B := 1 + t ^ p
  let q := 1 - 1 / p
  have hB : 0 < B := by dsimp [B]; positivity
  have hj : t ^ (p - 2) * t = t ^ (p - 1) := by
    rw [← Real.rpow_add_one ht.ne']
    congr 1
    ring
  have hb : B ^ (1 / p - 1) = (B ^ q)⁻¹ := by
    rw [← Real.rpow_neg hB.le]
    congr 1
    dsimp [q]
    ring
  have he : p * q = p - 1 := by dsimp [q]; field_simp [hp0.ne']
  have hf : 1 - B⁻¹ = t ^ p / B := by
    calc
      _ = (B - 1) / B := by field_simp [hB.ne']
      _ = _ := by dsimp [B]; ring
  have hright : (1 - B⁻¹) ^ q = t ^ (p - 1) * (B ^ q)⁻¹ := by
    rw [hf, Real.div_rpow (Real.rpow_nonneg ht.le p) hB.le,
      ← Real.rpow_mul ht.le, he, div_eq_mul_inv]
  unfold planeSlope
  rw [abs_of_pos ht]
  change (t ^ (p - 2) * t) * B ^ (1 / p - 1) = (1 - B⁻¹) ^ q
  rw [hj, hb]
  exact hright.symm

theorem tendsto_planeSlope_atTop {p : ℝ} (hp : 2 < p) :
    Tendsto (planeSlope p) atTop (𝓝 1) := by
  have hb := plane_base_atTop (p := p) (by linarith : 0 < p)
  have h := (tendsto_const_nhds.sub hb.inv_tendsto_atTop).rpow_const
    (p := 1 - 1 / p) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
  have hh : Tendsto (fun t : ℝ =>
      (1 - (1 + |t| ^ p)⁻¹) ^ (1 - 1 / p)) atTop (𝓝 1) := by simpa using h
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [planeSlope_positive hp ht]

theorem tendsto_planePhi_sub_mul_planeSlope_atTop {p : ℝ} (hp : 2 < p) :
    Tendsto (fun t : ℝ => planePhi p t - t * planeSlope p t) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hy : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one hp0).2 (by linarith)
    linarith
  have h := (tendsto_rpow_neg_atTop hy).comp (plane_base_atTop hp0)
  have hh : Tendsto (fun t : ℝ =>
      (1 + |t| ^ p) ^ (1 / p - 1)) atTop (𝓝 0) := by simpa only [neg_sub, Function.comp_def] using h
  apply hh.congr'
  filter_upwards [] with t
  rw [planePhi_sub_mul_planeSlope hp t]

end HlawkaSchatten.AboveExponent
