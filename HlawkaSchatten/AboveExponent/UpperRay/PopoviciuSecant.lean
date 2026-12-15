/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.FixedTrialFactorIdentities
public import HlawkaSchatten.DiagonalConstruction.ScalarEnvelope
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! # Original Popoviciu secant and both normalized lower fences -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set

noncomputable def popoviciuSecant (p z : ℝ) : ℝ :=
  2*(1-scalarEnvelopeRoot p z)/(1-z)

/-- The positive root tangent follows from Bernoulli at the root, including zero increment. -/
theorem positive_root_tangent {p v : ℝ} (hp : 1 ≤ p) (hv : 0 ≤ v) :
    (1+v)^(1/p) ≤ 1+v/p := by
  have hp0 : 0<p := zero_lt_one.trans_le hp
  let r : ℝ := (1+v)^(1/p)
  have hr : 0<r := Real.rpow_pos_of_pos (by linarith) _
  have he : r^p=1+v := by
    dsimp only [r]
    rw [← Real.rpow_mul (by linarith : (0:ℝ)≤1+v),one_div_mul_cancel hp0.ne',Real.rpow_one]
  have h := one_add_mul_self_le_rpow_one_add (s:=r-1) (by linarith : -1≤r-1) hp
  rw [show 1+(r-1)=r by ring,he] at h
  have hc : v/p*p=v := div_mul_cancel₀ v hp0.ne'
  change r ≤ 1+v/p
  apply (mul_le_mul_iff_right₀ hp0).mp
  nlinarith only [h,hc]

theorem scalar_envelope_root_tangent {p z : ℝ} (hp : 1 ≤ p) (hz : 0 ≤ z) :
    scalarEnvelopeRoot p z ≤ (1+z^p/p)/(2:ℝ)^(1/p) := by
  unfold scalarEnvelopeRoot
  rw [Real.div_rpow (by positivity : (0:ℝ)≤1+z^p) (by norm_num : (0:ℝ)≤2)]
  exact div_le_div_of_nonneg_right (positive_root_tangent hp (Real.rpow_nonneg hz p))
    (Real.rpow_nonneg (by norm_num) _)

/-- Original stronger secant fence, with its complete positive denominator. -/
theorem popoviciu_secant_tangent {p z : ℝ} (hp : 1 ≤ p) (hz : 0 ≤ z) (hz1 : z<1) :
    FixedTrial.base p*(1-z^p/(p*((2:ℝ)^(1/p)-1)))/(1-z) ≤ popoviciuSecant p z := by
  have hp0 : 0<p := zero_lt_one.trans_le hp
  have hroot := scalar_envelope_root_tangent hp hz
  have hq0 : 0<(2:ℝ)^(1/p) := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : 1<(2:ℝ)^(1/p) := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hp0)
  have he : FixedTrial.base p*(1-z^p/(p*((2:ℝ)^(1/p)-1))) =
      2*(1-(1+z^p/p)/(2:ℝ)^(1/p)) := by
    unfold FixedTrial.base
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    field_simp [hp0.ne',hq0.ne',(sub_pos.mpr hq1).ne']
    ring
  unfold popoviciuSecant
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith only [hroot]) (sub_pos.mpr hz1).le

theorem popoviciu_root_denominator_log {p : ℝ} (hp : 0<p) :
    Real.log 2 ≤ p*((2:ℝ)^(1/p)-1) := by
  have h := Real.add_one_le_exp (Real.log 2/p)
  have he : Real.exp (Real.log 2/p)=(2:ℝ)^(1/p) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have hc : p*(Real.log 2/p)=Real.log 2 := mul_div_cancel₀ _ hp.ne'
  nlinarith only [hm,hc]

/-- The weaker log-two fence is useful uniformly at the actual 1/3 lower endpoint. -/
theorem popoviciu_secant_log_lower {p z : ℝ} (hp : 1 ≤ p) (hz : 0 ≤ z) (hz1 : z<1) :
    FixedTrial.base p*(1-z^p/Real.log 2)/(1-z) ≤ popoviciuSecant p z := by
  have hp0 : 0<p := zero_lt_one.trans_le hp
  have hlog : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_left (Real.rpow_nonneg hz p) hlog
    (popoviciu_root_denominator_log hp0)
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) (FixedTrial.base_pos hp0).le
  exact (div_le_div_of_nonneg_right hm (sub_pos.mpr hz1).le).trans
    (popoviciu_secant_tangent hp hz hz1)

/-- Convexity of the actual two-point norm makes this secant increasing on the original half-open domain. -/
theorem popoviciu_secant_monotone {p : ℝ} (hp : 1 ≤ p) :
    MonotoneOn (popoviciuSecant p) (Ico 0 1) := by
  intro z hz v hv hzv
  have h := antitoneOn_scalarEnvelope hp hz hv hzv
  unfold scalarEnvelope at h
  have hh := (div_le_div_iff₀
    (scalarEnvelope_denominator_pos (zero_lt_one.trans_le hp) hv.1 hv.2)
    (scalarEnvelope_denominator_pos (zero_lt_one.trans_le hp) hz.1 hz.2)).mp h
  unfold popoviciuSecant
  apply (div_le_div_iff₀ (sub_pos.mpr hz.2) (sub_pos.mpr hv.2)).mpr
  nlinarith only [hh]

end HlawkaSchatten.AboveExponent.UpperRay
