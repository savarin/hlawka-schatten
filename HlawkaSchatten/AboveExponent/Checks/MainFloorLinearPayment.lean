/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorDecomposition
/-! # Original full three-column linear and plain-bonus interpolation -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry

/-- The actual plain unit-row lower bound survives both closed knots, including zero entries and zero weights. -/
theorem floor_plain_row_two_knot {a b t0 t1 : ℝ} (y : Fin 3 → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (ht0 : 0<t0) (ht1 : 0<t1)
    (hy : ∀ i,0 ≤ y i) (hmass : 1 ≤ ∑ i,y i^(1+(a*t0+b*t1))) :
    1 ≤ a*(∑ i,y i^(1+t0))+b*(∑ i,y i^(1+t1)) := by
  have hh (i : Fin 3) : y i^(1+(a*t0+b*t1)) ≤ a*y i^(1+t0)+b*y i^(1+t1) := by
    have h := two_knot_positive_power_lower (g0:=1) (g1:=1) ha hb hab
      (by norm_num) (by norm_num) (hy i) (by linarith only [ht0] : 0<1+t0)
      (by linarith only [ht1] : 0<1+t1)
    rw [show a*(1+t0)+b*(1+t1)=1+(a*t0+b*t1) by nlinarith only [hab]] at h
    simpa only [Real.one_rpow,one_mul,mul_one] using h
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hh i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  exact hmass.trans hsum

/-- The original varying-g fee pays all actual pair columns AFTER length reconstruction. -/
theorem floor_linear_two_knot {a b g0 g1 t0 t1 fee0 fee1 : ℝ}
    (n xyz pairs : Fin 3 → ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hg0 : 0<g0) (hg1 : 0<g1) (hg : g0 ≤ g1)
    (hx : ∀ i,0 ≤ xyz i) (hcap0 : ∀ i,g0*xyz i ≤ 1) (hcap1 : ∀ i,g1*xyz i ≤ 1)
    (hn : ∀ i,0 ≤ n i) (hy : ∀ i j,0 ≤ y i j) (hy1 : ∀ (i : Fin 3) (j : Fin 3),y i j.succ ≤ 1)
    (ht0 : 0<t0) (ht : t0 ≤ t1)
    (hp0 : ∀ i,y i 0^(a*t0+b*t1)+n i*y i i.succ^(a*t0+b*t1)=pairs i)
    (hp1 : ∀ i,n (projectionNext i)*y i (projectionNext i).succ^(a*t0+b*t1)+
      n (projectionPrev i)*y i (projectionPrev i).succ^(a*t0+b*t1)=pairs i)
    (hPN : ∀ i,pairs i ≤ n (projectionNext i)+n (projectionPrev i))
    (hf0 : (g0-g1)^2/(8*min g0 g1) ≤ fee0)
    (hf1 : (g0-g1)^2/(8*min g0 g1) ≤ fee1) :
    (∑ i,pairs i) ≤ a*(dddFloorLinear n xyz g0 t0 y+fee0*dddFeeShape n xyz)+
      b*(dddFloorLinear n xyz g1 t1 y+fee1*dddFeeShape n xyz) := by
  let K := (g0-g1)^2/(8*min g0 g1)
  have hc (i : Fin 3) := two_knot_column_fee_payment (dddFloorColumnArgs y i)
    ha hb hab hg0 hg1 hg (hx i) (hcap0 i) (hcap1 i) (hn i)
    (hn (projectionNext i)) (hn (projectionPrev i))
    (by intro j;fin_cases j <;> simpa [dddFloorColumnArgs] using hy i _)
    (by simpa [dddFloorColumnArgs] using hy1 i (projectionNext i))
    (by simpa [dddFloorColumnArgs] using hy1 i (projectionPrev i)) ht0 ht
    (by simpa [dddFloorColumnArgs] using hp0 i)
    (by simpa [dddFloorColumnArgs] using hp1 i) (hPN i)
  have hshape : dddFeeShape n xyz=∑ i,xyz i*(n (projectionNext i)+n (projectionPrev i)) := by
    simp [dddFeeShape,Fin.sum_univ_three,projectionNext,projectionPrev]
    ring
  have hs0 : 0 ≤ dddFeeShape n xyz := by
    rw [hshape]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i)
      (add_nonneg (hn (projectionNext i)) (hn (projectionPrev i)))
  have hfees : K ≤ a*fee0+b*fee1 := by
    have h0 := mul_le_mul_of_nonneg_left hf0 ha
    have h1 := mul_le_mul_of_nonneg_left hf1 hb
    have hK : a*K+b*K=K := by rw [← add_mul,hab,one_mul]
    change a*K ≤ a*fee0 at h0
    change b*K ≤ b*fee1 at h1
    linarith only [h0,h1,hK]
  have hfee := mul_le_mul_of_nonneg_right hfees hs0
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hc i
  simp_rw [← ddd_floor_column_reindex] at hh
  have hid : (∑ i,(a*(∑ j : Fin 4,dddCoefficient n xyz g0 j i*y i j^t0)+
        b*(∑ j : Fin 4,dddCoefficient n xyz g1 j i*y i j^t1)+
        xyz i*K*(n (projectionNext i)+n (projectionPrev i))))=
      a*dddFloorLinear n xyz g0 t0 y+b*dddFloorLinear n xyz g1 t1 y+K*dddFeeShape n xyz := by
    rw [hshape]
    simp only [dddFloorLinear,Fin.sum_univ_three]
    ring
  change (∑ i,pairs i) ≤ ∑ i,_ at hh
  change (∑ i,pairs i) ≤ _
  change (∑ i,pairs i) ≤ ∑ i,(a*(∑ j : Fin 4,dddCoefficient n xyz g0 j i*y i j^t0)+
      b*(∑ j : Fin 4,dddCoefficient n xyz g1 j i*y i j^t1)+
      xyz i*K*(n (projectionNext i)+n (projectionPrev i))) at hh
  rw [hid] at hh
  nlinarith only [hh,hfee]

end HlawkaSchatten.AboveExponent
