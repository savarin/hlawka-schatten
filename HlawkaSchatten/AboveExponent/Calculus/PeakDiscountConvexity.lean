/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Calculus.PeakDiscountClosedDomain
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! # Original discounted last-column bonus is convex on the full closed knot interval -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- Exact derivative identities and the original closed reserve discharge log convexity. -/
theorem peak_discount_log_convex :
    ConvexOn ℝ (Set.Icc (4/13:ℝ) (24/41))
      (fun t => Real.log (peakDiscountBeta peakDiscountC t)) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg
    (f' := peakDiscountLogSlope peakDiscountC)
    (f'' := fun t => peakDiscountC*peakDiscountExp peakDiscountC t*
      (2*t*peakDiscountBeta peakDiscountC t-peakDiscountC)/(t^4*peakDiscountBeta peakDiscountC t^2))
    (convex_Icc _ _)
  · intro t ht
    have hp := peak_discount_closed_parameter ht
    exact (peak_discount_log_hasDerivAt peakDiscountC t hp.1.ne'
      (peak_discount_beta_pos peak_discount_c_pos hp.1).ne').continuousAt.continuousWithinAt
  · intro t ht
    have hp := peak_discount_closed_parameter (interior_subset ht)
    exact (peak_discount_log_hasDerivAt peakDiscountC t hp.1.ne'
      (peak_discount_beta_pos peak_discount_c_pos hp.1).ne').hasDerivWithinAt
  · intro t ht
    have hp := peak_discount_closed_parameter (interior_subset ht)
    exact (peak_discount_logSlope_hasDerivAt peakDiscountC t hp.1.ne'
      (peak_discount_beta_pos peak_discount_c_pos hp.1).ne').hasDerivWithinAt
  · intro t ht
    have hc := peak_discount_closed_log_reserve (interior_subset ht)
    have he : 0<peakDiscountExp peakDiscountC t := Real.exp_pos _
    exact div_nonneg (mul_nonneg (mul_nonneg peak_discount_c_pos.le he.le) hc.le)
      (mul_nonneg (pow_nonneg (peak_discount_closed_parameter (interior_subset ht)).1.le 4)
        (sq_nonneg _))

/-- Every original last-column scalar bonus, INCLUDING zero angular entry, is convex in t. -/
theorem peak_discount_power_convex {Y : ℝ} (hY : 0 ≤ Y) :
    ConvexOn ℝ (Set.Icc (4/13:ℝ) (24/41))
      (fun t => peakDiscountBeta peakDiscountC t*Y^(1+t)) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hm : a*x+b*y ∈ Set.Icc (4/13:ℝ) (24/41) := by
    simpa only [smul_eq_mul] using (convex_Icc (4/13:ℝ) (24/41)) hx hy ha hb hab
  have hB (z : ℝ) (hz : z ∈ Set.Icc (4/13:ℝ) (24/41)) : 0<peakDiscountBeta peakDiscountC z :=
    peak_discount_beta_pos peak_discount_c_pos (peak_discount_closed_parameter hz).1
  simp only [smul_eq_mul]
  by_cases hzero : Y=0
  · have hx1 : (1:ℝ)+x ≠ 0 := by linarith only [(peak_discount_closed_parameter hx).1]
    have hy1 : (1:ℝ)+y ≠ 0 := by linarith only [(peak_discount_closed_parameter hy).1]
    have hm1 : (1:ℝ)+(a*x+b*y) ≠ 0 := by linarith only [(peak_discount_closed_parameter hm).1]
    simp only [hzero,Real.zero_rpow hx1,Real.zero_rpow hy1,Real.zero_rpow hm1,
      mul_zero,add_zero,le_refl]
  · have hY0 : 0<Y := lt_of_le_of_ne hY (Ne.symm hzero)
    let F (t : ℝ) := Real.log (peakDiscountBeta peakDiscountC t)+(1+t)*Real.log Y
    have hj := peak_discount_log_convex.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hj
    have hlin := congrArg (fun v : ℝ => v*Real.log Y) hab
    have hinner : F (a*x+b*y) ≤ a*F x+b*F y := by
      dsimp only [F]
      nlinarith only [hj,hlin]
    have he := convexOn_exp.2 (Set.mem_univ (F x)) (Set.mem_univ (F y)) ha hb hab
    simp only [smul_eq_mul] at he
    have hfinal := (Real.exp_le_exp.mpr hinner).trans he
    have hid (z : ℝ) (hz : z ∈ Set.Icc (4/13:ℝ) (24/41)) :
        Real.exp (F z)=peakDiscountBeta peakDiscountC z*Y^(1+z) := by
      dsimp only [F]
      rw [Real.exp_add,Real.exp_log (hB z hz),Real.rpow_def_of_pos hY0]
      congr 1
      congr 1
      ring
    rw [hid _ hm,hid _ hx,hid _ hy] at hfinal
    exact hfinal

end HlawkaSchatten.AboveExponent
