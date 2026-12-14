/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.SignedPower
public import HlawkaSchatten.ScalarBregman
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The two-coordinate integral kernel

The density is half the second derivative of the unit vertical slice.
The derivatives here include the scalar point zero.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten Calculus

noncomputable def planePhi (p t : ℝ) : ℝ := (1 + |t| ^ p) ^ (1 / p)
noncomputable def planeSlope (p t : ℝ) : ℝ :=
  (|t| ^ (p - 2) * t) * (1 + |t| ^ p) ^ (1 / p - 1)
noncomputable def planeDensity (p t : ℝ) : ℝ :=
  ((p - 1) / 2) * |t| ^ (p - 2) * (1 + |t| ^ p) ^ (1 / p - 2)

private theorem plane_abs_euler {p : ℝ} (hp : 0 < p) (t : ℝ) :
    (|t| ^ (p - 2) * t) * t = |t| ^ p := by
  have h := powerGradient_mul_self hp t
  unfold powerGradient powerPotential at h
  calc
    _ = p * (|t| ^ p / p) := h
    _ = |t| ^ p := by field_simp

theorem hasDerivAt_planePhi {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (planePhi p) (planeSlope p t) t := by
  have hp0 : 0 < p := by linarith
  have hb : 0 < 1 + |t| ^ p := by positivity
  have h := ((hasDerivAt_abs_rpow t (by linarith : 1 < p)).const_add 1).rpow_const
    (p := 1 / p) (Or.inl hb.ne')
  convert! h using 1
  unfold planeSlope
  field_simp [hp0.ne']

theorem hasDerivAt_planeSlope {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (planeSlope p) (2 * planeDensity p t) t := by
  have hp0 : 0 < p := by linarith
  have hb : 0 < 1 + |t| ^ p := by positivity
  have hbase := (hasDerivAt_abs_rpow t (by linarith : 1 < p)).const_add 1
  have hf := hbase.rpow_const (p := 1 / p - 1) (Or.inl hb.ne')
  have h := (hasDerivAt_signedPowerSlope hp t).mul hf
  have hstep : (1 + |t| ^ p) ^ (1 / p - 1) =
      (1 + |t| ^ p) ^ (1 / p - 2) * (1 + |t| ^ p) := by
    rw [← Real.rpow_add_one hb.ne']
    congr 1
    ring
  have hsq : (|t| ^ (p - 2) * t) ^ 2 = |t| ^ (p - 2) * |t| ^ p := by
    calc
      _ = |t| ^ (p - 2) * ((|t| ^ (p - 2) * t) * t) := by ring
      _ = _ := by rw [plane_abs_euler hp0]
  have he : (p - 1) * |t| ^ (p - 2) * (1 + |t| ^ p) ^ (1 / p - 1) +
      (|t| ^ (p - 2) * t) *
        ((p * |t| ^ (p - 2) * t) * (1 / p - 1) *
          (1 + |t| ^ p) ^ (1 / p - 1 - 1)) = 2 * planeDensity p t := by
    rw [show 1 / p - 1 - 1 = 1 / p - 2 by ring, hstep]
    calc
      _ = (p - 1) * (1 + |t| ^ p) ^ (1 / p - 2) *
          (|t| ^ (p - 2) * (1 + |t| ^ p) - (|t| ^ (p - 2) * t) ^ 2) := by
        field_simp [hp0.ne']
        ring
      _ = (p - 1) * (1 + |t| ^ p) ^ (1 / p - 2) * |t| ^ (p - 2) := by
        rw [hsq]
        ring
      _ = 2 * planeDensity p t := by unfold planeDensity; ring
  convert! h using 1
  exact he.symm

end HlawkaSchatten.AboveExponent
