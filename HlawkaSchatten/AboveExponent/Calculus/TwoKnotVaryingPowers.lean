/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Calculus.WeightedMeanLoss
public import HlawkaSchatten.AboveExponent.Calculus.OriginalKnotConvexity
public import HlawkaSchatten.AboveExponent.Calculus.TwoKnotAngularInterpolation

/-! # Original varying-g power comparisons for floor and peak interpolation -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- Weighted AM-GM, including zero angular entries and zero mixing weights. -/
theorem two_knot_positive_power_lower {a b g0 g1 Y t0 t1 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hY : 0 ≤ Y)
    (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (g0^a*g1^b)*Y^(a*t0+b*t1) ≤ a*g0*Y^t0+b*g1*Y^t1 := by
  have hmix : 0 < a*t0+b*t1 := by
    have hm : 0 < min t0 t1 := lt_min ht0 ht1
    have h0 := mul_le_mul_of_nonneg_left (min_le_left t0 t1) ha
    have h1 := mul_le_mul_of_nonneg_left (min_le_right t0 t1) hb
    have he : a*min t0 t1+b*min t0 t1=min t0 t1 := by rw [← add_mul,hab,one_mul]
    linarith only [hm,h0,h1,he]
  by_cases hz : Y=0
  · simp only [hz,Real.zero_rpow ht0.ne',Real.zero_rpow ht1.ne',Real.zero_rpow hmix.ne',
      mul_zero,add_zero,le_refl]
  · have hY0 : 0 < Y := lt_of_le_of_ne hY (Ne.symm hz)
    have h := Real.geom_mean_le_arith_mean2_weighted ha hb
      (mul_nonneg hg0.le (Real.rpow_nonneg hY t0))
      (mul_nonneg hg1.le (Real.rpow_nonneg hY t1)) hab
    have he : (g0*Y^t0)^a*(g1*Y^t1)^b = (g0^a*g1^b)*Y^(a*t0+b*t1) := by
      rw [Real.mul_rpow hg0.le (Real.rpow_nonneg hY t0),
        Real.mul_rpow hg1.le (Real.rpow_nonneg hY t1),
        ← Real.rpow_mul hY, ← Real.rpow_mul hY,
        show a*t0+b*t1=t0*a+t1*b by ring,Real.rpow_add hY0]
      ring
    rw [he] at h
    simpa only [mul_assoc] using h

/-- The original fee pays the changing positive coefficient, with no multiplier cap. -/
theorem two_knot_positive_power_with_fee {a b g0 g1 Y t0 t1 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hY : 0 ≤ Y)
    (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (a*g0+b*g1-(g0-g1)^2/(8*min g0 g1))*Y^(a*t0+b*t1) ≤
      a*g0*Y^t0+b*g1*Y^t1 := by
  have hf := weighted_mean_loss_original ha hb hab hg0 hg1
  have hp := mul_le_mul_of_nonneg_right (show a*g0+b*g1-(g0-g1)^2/(8*min g0 g1) ≤
      g0^a*g1^b by linarith only [hf]) (Real.rpow_nonneg hY (a*t0+b*t1))
  exact hp.trans (two_knot_positive_power_lower ha hb hab hg0 hg1 hY ht0 ht1)

/-- Complementary coefficients and Y^t have the SAME order on the original input domain Y<=1. -/
theorem two_knot_complement_power_lower {a b c0 c1 Y t0 t1 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc : c1 ≤ c0)
    (hY : 0 ≤ Y) (hY1 : Y ≤ 1) (ht0 : 0 < t0) (ht : t0 ≤ t1) :
    (a*c0+b*c1)*Y^(a*t0+b*t1) ≤ a*c0*Y^t0+b*c1*Y^t1 := by
  have hp := (original_power_exponent_convex hY ht0).2
    (show t0 ∈ Set.Ici t0 from le_rfl) (show t1 ∈ Set.Ici t0 from ht) ha hb hab
  simp only [smul_eq_mul] at hp
  have hpow := Real.rpow_le_rpow_of_exponent_ge' hY hY1 ht0.le ht
  have hcov := two_knot_product_lower ha hb hab
    (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hpow))
  have hcm : 0 ≤ a*c0+b*c1 := add_nonneg (mul_nonneg ha hc0) (mul_nonneg hb hc1)
  exact (mul_le_mul_of_nonneg_left hp hcm).trans hcov

end HlawkaSchatten.AboveExponent
