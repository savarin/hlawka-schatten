/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakBonusPayment
public import HlawkaSchatten.AboveExponent.Checks.MainFloorLinearPayment
/-! # Every original peak component pays the actual pair target and all row bonuses -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry

/-- Full original two-knot peak payment, without dropping a cap, an offset, a multiplier or a beta fence. -/
theorem peak_full_two_knot_lower {a b L0 L1 t0 t1 beta0 beta1 fee0 fee1 ell : ℝ}
    (n xyz d pairs : Fin 3 → ℝ) (E : Fin 4 → ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hL0 : 0<L0) (hL1 : 0<L1) (hL : L0 ≤ L1)
    (hx : ∀ i,0 ≤ xyz i) (hcap0 : ∀ i,L0*xyz i ≤ 1) (hcap1 : ∀ i,L1*xyz i ≤ 1)
    (hn : ∀ i,0 ≤ n i) (hy : ∀ i j,0 ≤ y i j) (hy1 : ∀ (i : Fin 3) (j : Fin 3),y i j.succ ≤ 1)
    (ht0 : t0 ∈ Set.Icc (4/13:ℝ) (24/41)) (ht1 : t1 ∈ Set.Icc (4/13:ℝ) (24/41)) (ht : t0 ≤ t1)
    (hp0 : ∀ i,y i 0^(a*t0+b*t1)+n i*y i i.succ^(a*t0+b*t1)=pairs i)
    (hp1 : ∀ i,n (projectionNext i)*y i (projectionNext i).succ^(a*t0+b*t1)+
      n (projectionPrev i)*y i (projectionPrev i).succ^(a*t0+b*t1)=pairs i)
    (hPN : ∀ i,pairs i ≤ n (projectionNext i)+n (projectionPrev i))
    (hf0 : (L0-L1)^2/(8*min L0 L1) ≤ fee0) (hf1 : (L0-L1)^2/(8*min L0 L1) ≤ fee1)
    (hE : ∀ h,0 ≤ E h) (hell : ell ≤ a*L0+b*L1) (hell2 : ell<2)
    (hbudget : ∀ i,ell*y i 0+(2-ell)*(y i 1+y i 2+y i 3)=2)
    (hP0 : 0 ≤ ∑ i,(1-y i 0)) (hPd : 0 ≤ ∑ i,d i*(1-y i 0))
    (hbeta0 : peakDiscountBeta peakDiscountC t0 ≤ beta0)
    (hbeta1 : peakDiscountBeta peakDiscountC t1 ≤ beta1)
    (hmass : ∀ h,1 ≤ peakBonusValue (fun i => y i h) (a*t0+b*t1)
      (peakDiscountBeta peakDiscountC (a*t0+b*t1))) :
    (∑ i,pairs i)+(∑ h,E h) ≤
      a*dddPeakFunctional n xyz d E t0 L0 beta0 (fee0*dddFeeShape n xyz) y+
      b*dddPeakFunctional n xyz d E t1 L1 beta1 (fee1*dddFeeShape n xyz) y := by
  have ht0pos := (peak_discount_closed_parameter ht0).1
  have ht1pos := (peak_discount_closed_parameter ht1).1
  have hlin := floor_linear_two_knot n xyz pairs y ha hb hab hL0 hL1 hL hx hcap0 hcap1
    hn hy hy1 ht0pos ht hp0 hp1 hPN hf0 hf1
  have hang := peak_angular_two_knot_nonneg d y ha hb hab ht0pos.le ht1pos.le ht hL
    hell hell2 hbudget hP0 hPd
  have hbonus (h : Fin 4) := peak_bonus_row_two_knot (fun i => y i h) ha hb hab ht0 ht1
    (fun i => hy i h) hbeta0 hbeta1 (hmass h)
  have hsum : (∑ h,E h) ≤ a*(∑ h,E h*peakBonusValue (fun i => y i h) t0 beta0)+
      b*(∑ h,E h*peakBonusValue (fun i => y i h) t1 beta1) := by
    calc
      _ = ∑ h,E h*1 := by simp
      _ ≤ ∑ h,E h*(a*peakBonusValue (fun i => y i h) t0 beta0+
          b*peakBonusValue (fun i => y i h) t1 beta1) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hbonus h) (hE h)
      _ = _ := by simp only [Fin.sum_univ_four];ring
  rw [ddd_peak_functional_decomposition,ddd_peak_functional_decomposition]
  nlinarith only [hlin,hsum,hang]

end HlawkaSchatten.AboveExponent
