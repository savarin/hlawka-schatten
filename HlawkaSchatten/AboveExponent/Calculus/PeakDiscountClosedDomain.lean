/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Calculus.PeakDiscountReserve
public import HlawkaSchatten.AboveExponent.Calculus.PeakDiscountDifferentiation
/-! # Original .68 discount on the entire closed reciprocal-knot interval -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def peakDiscountC : ℝ := -Real.log (17/25:ℝ)

theorem peak_discount_c_pos : 0<peakDiscountC := by
  dsimp only [peakDiscountC]
  exact neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))

/-- The same beta never vanishes on the positive reciprocal-exponent half-line. -/
theorem peak_discount_beta_pos {c t : ℝ} (hc : 0<c) (ht : 0<t) : 0<peakDiscountBeta c t := by
  have h : -c*(1+1/t)<0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (by positivity)
  have he : Real.exp (-c*(1+1/t))<1 := Real.exp_lt_one_iff.mpr h
  exact sub_pos.mpr he

/-- The exponential discount is EXACTLY the original real .68 power, with no enclosure hypothesis. -/
theorem peak_discount_beta_eq_power (t : ℝ) :
    peakDiscountBeta peakDiscountC t=1-(17/25:ℝ)^(1+1/t) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<17/25)]
  dsimp only [peakDiscountBeta,peakDiscountExp,peakDiscountC]
  congr 2
  ring

/-- Every point of the full closed reciprocal-knot interval has its original closed exponent. -/
theorem peak_discount_closed_parameter {t : ℝ} (ht : t ∈ Set.Icc (4/13:ℝ) (24/41)) :
    0<t ∧ (65/24:ℝ) ≤ 1+1/t ∧ 1+1/t ≤ 17/4 := by
  have ht0 : 0<t := lt_of_lt_of_le (by norm_num) ht.1
  have hlo := one_div_le_one_div_of_le ht0 ht.2
  have hhi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4/13) ht.1
  norm_num at hlo hhi
  refine ⟨ht0,?_,?_⟩ <;> rw [one_div t] <;> linarith only [hlo,hhi]

/-- The original closed-knot reserve pays the numerator of log beta's second derivative. -/
theorem peak_discount_closed_log_reserve {t : ℝ} (ht : t ∈ Set.Icc (4/13:ℝ) (24/41)) :
    0<2*t*peakDiscountBeta peakDiscountC t-peakDiscountC := by
  have hp := peak_discount_closed_parameter ht
  have h := peak_discount_curvature_reserve_closed hp.2.1 hp.2.2
  change 0<2*(1-(17/25:ℝ)^(1+1/t))-peakDiscountC*((1+1/t)-1) at h
  rw [← peak_discount_beta_eq_power] at h
  have hm := mul_pos h hp.1
  have he : (2*peakDiscountBeta peakDiscountC t-peakDiscountC*((1+1/t)-1))*t=
      2*t*peakDiscountBeta peakDiscountC t-peakDiscountC := by
    field_simp [hp.1.ne']
    ring
  rwa [he] at hm

end HlawkaSchatten.AboveExponent
