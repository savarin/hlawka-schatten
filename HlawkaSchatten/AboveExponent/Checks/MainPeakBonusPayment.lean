/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakMixture
public import HlawkaSchatten.AboveExponent.Calculus.PeakAngularPayment
public import HlawkaSchatten.AboveExponent.Calculus.PeakDiscountConvexity
public import HlawkaSchatten.AboveExponent.Calculus.OriginalKnotConvexity
/-! # All original peak row bonuses and their exact full-score decomposition -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def peakBonusValue (Y : Fin 3 → ℝ) (t beta : ℝ) : ℝ :=
  min 1 (Y 0^(1+t))+min 1 (Y 1^(1+t))+beta*Y 2^(1+t)

/-- The exact full score retains ALL four bonuses and all3distinct angular multipliers. -/
theorem ddd_peak_functional_decomposition (n xyz d : Fin 3 → ℝ) (E : Fin 4 → ℝ)
    (t L beta fee : ℝ) (y : Fin 3 → Fin 4 → ℝ) :
    dddPeakFunctional n xyz d E t L beta fee y=
      fee+dddFloorLinear n xyz L t y+(∑ h : Fin 4,E h*peakBonusValue (fun i => y i h) t beta)+
        dddPeakAngular d t L y := by
  norm_num [dddPeakFunctional,dddPeakScalar,peakBonusValue,dddFloorLinear,dddPeakAngular,
    Fin.sum_univ_three,Fin.sum_univ_four] <;> ring <;> simp

/-- A true actual discounted row is paid by the SAME two endpoint caps and original rational beta enclosures. -/
theorem peak_bonus_row_two_knot {a b t0 t1 beta0 beta1 : ℝ} (Y : Fin 3 → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (ht0 : t0 ∈ Set.Icc (4/13:ℝ) (24/41)) (ht1 : t1 ∈ Set.Icc (4/13:ℝ) (24/41))
    (hy : ∀ i,0 ≤ Y i)
    (hbeta0 : peakDiscountBeta peakDiscountC t0 ≤ beta0)
    (hbeta1 : peakDiscountBeta peakDiscountC t1 ≤ beta1)
    (hmass : 1 ≤ peakBonusValue Y (a*t0+b*t1) (peakDiscountBeta peakDiscountC (a*t0+b*t1))) :
    1 ≤ a*peakBonusValue Y t0 beta0+b*peakBonusValue Y t1 beta1 := by
  have hc0 := (original_capped_power_exponent_convex (hy 0) (by norm_num : (0:ℝ)<4/13)).2
    ht0.1 ht1.1 ha hb hab
  have hc1 := (original_capped_power_exponent_convex (hy 1) (by norm_num : (0:ℝ)<4/13)).2
    ht0.1 ht1.1 ha hb hab
  have hd := (peak_discount_power_convex (hy 2)).2 ht0 ht1 ha hb hab
  simp only [smul_eq_mul] at hc0 hc1 hd
  have hf0 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hbeta0 (Real.rpow_nonneg (hy 2) (1+t0))) ha
  have hf1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hbeta1 (Real.rpow_nonneg (hy 2) (1+t1))) hb
  dsimp only [peakBonusValue] at hmass ⊢
  nlinarith only [hmass,hc0,hc1,hd,hf0,hf1]

end HlawkaSchatten.AboveExponent
