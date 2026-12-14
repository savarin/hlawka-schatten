/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Calculus.TwoKnotAngularInterpolation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
/-! # Original comparable-multiplier peak angular payment -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def dddPeakAngular (d : Fin 3 → ℝ) (t L : ℝ) (y : Fin 3 → Fin 4 → ℝ) : ℝ :=
  ∑ i,(t*d i+1/10)*(2-L*y i 0-(2-L)*(y i 1+y i 2+y i 3))

/-- The SAME actual per-column budget gives the original residual without division. -/
theorem peak_column_angular_identity {ell L M y z : ℝ} (hbudget : ell*y+(2-ell)*z=2) :
    (2-ell)*(2*M-M*(L*y+(2-L)*z))=2*M*(L-ell)*(1-y) := by
  have h := congrArg (fun v : ℝ => M*(2-L)*v) hbudget
  nlinarith only [h]

/-- The three DISTINCT original multipliers separate into constant and comparable-d angular charges. -/
theorem peak_angular_sum_identity {ell t L : ℝ} (d : Fin 3 → ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (hbudget : ∀ i,ell*y i 0+(2-ell)*(y i 1+y i 2+y i 3)=2) :
    (2-ell)*dddPeakAngular d t L y=
      2*(L-ell)*(t*(∑ i,d i*(1-y i 0))+(1/10)*(∑ i,(1-y i 0))) := by
  have h0 := peak_column_angular_identity (M:=t*d 0+1/10) (L:=L) (hbudget 0)
  have h1 := peak_column_angular_identity (M:=t*d 1+1/10) (L:=L) (hbudget 1)
  have h2 := peak_column_angular_identity (M:=t*d 2+1/10) (L:=L) (hbudget 2)
  simp only [dddPeakAngular,Fin.sum_univ_three]
  nlinarith only [h0,h1,h2]

/-- Both original (P) charges and ordered t/L covariance pay ALL three original angular multipliers. -/
theorem peak_angular_two_knot_nonneg {a b t0 t1 L0 L1 ell : ℝ}
    (d : Fin 3 → ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1) (ht : t0 ≤ t1) (hL : L0 ≤ L1)
    (hell : ell ≤ a*L0+b*L1) (hell2 : ell<2)
    (hbudget : ∀ i,ell*y i 0+(2-ell)*(y i 1+y i 2+y i 3)=2)
    (hP0 : 0 ≤ ∑ i,(1-y i 0)) (hPd : 0 ≤ ∑ i,d i*(1-y i 0)) :
    0 ≤ a*dddPeakAngular d t0 L0 y+b*dddPeakAngular d t1 L1 y := by
  let P0 := ∑ i,(1-y i 0)
  let Pd := ∑ i,d i*(1-y i 0)
  have hcoef0 : 0 ≤ a*L0+b*L1-ell := sub_nonneg.mpr hell
  have hcoef1 := two_knot_common_angular_nonneg ha hb hab ht0 ht1
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht) (sub_nonpos.mpr hL)) hell
  have hn := mul_nonneg (by norm_num : (0:ℝ)≤2)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤1/10) hcoef0) hP0)
      (mul_nonneg hcoef1 hPd))
  have h0 := peak_angular_sum_identity (t:=t0) (L:=L0) d y hbudget
  have h1 := peak_angular_sum_identity (t:=t1) (L:=L1) d y hbudget
  have he : (2-ell)*(a*dddPeakAngular d t0 L0 y+b*dddPeakAngular d t1 L1 y)=
      2*((1/10)*(a*L0+b*L1-ell)*P0+
        (a*t0*(L0-ell)+b*t1*(L1-ell))*Pd) := by
    calc
      _ = a*((2-ell)*dddPeakAngular d t0 L0 y)+b*((2-ell)*dddPeakAngular d t1 L1 y) := by ring
      _ = a*(2*(L0-ell)*(t0*Pd+(1/10)*P0))+b*(2*(L1-ell)*(t1*Pd+(1/10)*P0)) := by
        rw [h0,h1]
      _ = _ := by rw [show b=1-a by linarith only [hab]];ring
  have hh : 0 ≤ (2-ell)*(a*dddPeakAngular d t0 L0 y+b*dddPeakAngular d t1 L1 y) := by
    rw [he]
    exact hn
  exact nonneg_of_mul_nonneg_right hh (sub_pos.mpr hell2)

end HlawkaSchatten.AboveExponent
