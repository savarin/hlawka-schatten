/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! # Original exponent transport of the two weighted Popoviciu tangents -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

/-- Positive-base power secants increase with the positive exponent; Bernoulli retains either sign of log(z). -/
theorem power_increment_secant_mono {z u v : ℝ}
    (hz : 0 < z) (hu : 0 < u) (huv : u ≤ v) :
    (z^u-1)/u ≤ (z^v-1)/v := by
  have hv : 0 < v := hu.trans_le huv
  have hr : 1 ≤ v/u := (le_div_iff₀ hu).mpr (by simpa only [one_mul] using huv)
  have hp : 0 < z^u := Real.rpow_pos_of_pos hz _
  have hb := one_add_mul_self_le_rpow_one_add (s:=z^u-1) (by linarith : -1≤z^u-1) hr
  rw [show 1+(z^u-1)=z^u by ring,←Real.rpow_mul hz.le] at hb
  have he : u*(v/u)=v := mul_div_cancel₀ _ hu.ne'
  rw [he] at hb
  have hm := mul_le_mul_of_nonneg_left hb hu.le
  have he2 : u*((v/u)*(z^u-1))=v*(z^u-1) := by field_simp [hu.ne']
  apply (div_le_div_iff₀ hu hv).mpr
  nlinarith only [hm,he2]

noncomputable def upperRayTangentValue (p z : ℝ) : ℝ :=
  z+(p-1)*(z-z^(p/(p-1)))

noncomputable def upperRayTangentRemainder (p x y V t : ℝ) : ℝ :=
  (V-t)*upperRayTangentValue p x+(V+t)*upperRayTangentValue p y-V-V^(-(p-1))

/-- Original L_z grows with p; no derivative or exponent slice is supplied by the caller. -/
theorem upperRayTangentValue_mono {p0 p z : ℝ}
    (hp0 : 1 < p0) (hpp : p0 ≤ p) (hz : 0 < z) :
    upperRayTangentValue p0 z ≤ upperRayTangentValue p z := by
  have hp : 1 < p := hp0.trans_le hpp
  have hu : 0 < 1/(p-1) := one_div_pos.mpr (sub_pos.mpr hp)
  have huv : 1/(p-1) ≤ 1/(p0-1) :=
    one_div_le_one_div_of_le (sub_pos.mpr hp0) (sub_le_sub_right hpp 1)
  have hf := power_increment_secant_mono hz hu huv
  have hm := mul_le_mul_of_nonneg_left hf hz.le
  have hrepr (t : ℝ) (ht : 1 < t) :
      upperRayTangentValue t z=z-z*((z^(1/(t-1))-1)/(1/(t-1))) := by
    have hs : t-1 ≠ 0 := (sub_pos.mpr ht).ne'
    have hq : t/(t-1)=1+1/(t-1) := by field_simp [hs];ring
    unfold upperRayTangentValue
    rw [hq,Real.rpow_add hz,Real.rpow_one]
    field_simp [hs]
    ring
  rw [hrepr p0 hp0,hrepr p hp]
  linarith only [hm]

/-- The complete original E(x,y,V,t) at p0 is a valid lower bound at every larger p. -/
theorem upperRayTangentRemainder_lower {p0 p x y V t : ℝ}
    (hp0 : 1 < p0) (hpp : p0 ≤ p) (hx : 0 < x) (hy : 0 < y)
    (hV : 1 ≤ V) (ht : |t| ≤ V) :
    upperRayTangentRemainder p0 x y V t ≤ upperRayTangentRemainder p x y V t := by
  have hh := abs_le.mp ht
  have hminus : 0 ≤ V-t := sub_nonneg.mpr hh.2
  have hplus : 0 ≤ V+t := by linarith only [hh.1]
  have h0 := mul_le_mul_of_nonneg_left (upperRayTangentValue_mono hp0 hpp hx) hminus
  have h1 := mul_le_mul_of_nonneg_left (upperRayTangentValue_mono hp0 hpp hy) hplus
  have hpow := Real.rpow_le_rpow_of_exponent_le hV (neg_le_neg (sub_le_sub_right hpp 1))
  unfold upperRayTangentRemainder
  linarith only [h0,h1,hpow]

end HlawkaSchatten.AboveExponent.UpperRay
