/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.M0ProfileConcavity
/-! # Original M0: positive perspective concavity and fixed-sum minimum -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem upperRayM0_concave_mix {Y0 Z0 Y1 Z1 u v : ℝ}
    (hY0 : 0 < Y0) (hZ0 : 0 < Z0) (hY1 : 0 < Y1) (hZ1 : 0 < Z1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    u*upperRayM0 Y0 Z0+v*upperRayM0 Y1 Z1 ≤
      upperRayM0 (u*Y0+v*Y1) (u*Z0+v*Z1) := by
  let W := u*Z0+v*Z1
  let Y := u*Y0+v*Y1
  have hW : 0 < W := by
    dsimp only [W]
    by_cases hu0 : u=0
    · have hv1 : v=1 := by linarith only [huv,hu0]
      simpa only [hu0,hv1,zero_mul,zero_add,one_mul] using hZ1
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hu (Ne.symm hu0)) hZ0)
        (mul_nonneg hv hZ1.le)
  have hY : 0 < Y := by
    dsimp only [Y]
    by_cases hu0 : u=0
    · have hv1 : v=1 := by linarith only [huv,hu0]
      simpa only [hu0,hv1,zero_mul,zero_add,one_mul] using hY1
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hu (Ne.symm hu0)) hY0)
        (mul_nonneg hv hY1.le)
  let a := u*Z0/W
  let b := v*Z1/W
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hu hZ0.le) hW.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hv hZ1.le) hW.le
  have hab : a+b=1 := by
    dsimp only [a,b]
    rw [←add_div]
    exact div_self hW.ne'
  have he : a*(Y0/Z0)+b*(Y1/Z1)=Y/W := by
    dsimp only [a,b,Y,W]
    field_simp
    <;> ring
  have hc := upperRayM0Profile_concave.2 (div_pos hY0 hZ0) (div_pos hY1 hZ1) ha hb hab
  simp only [smul_eq_mul] at hc
  rw [he] at hc
  have hm := mul_le_mul_of_nonneg_left hc hW.le
  rw [upperRayM0_eq_perspective hY0 hZ0,upperRayM0_eq_perspective hY1 hZ1,
    upperRayM0_eq_perspective hY hW]
  convert! hm using 1
  dsimp only [a,b]
  field_simp
  <;> ring

theorem upperRayM0_mono_second {Y Z0 Z1 : ℝ}
    (hY : 0 < Y) (hZ0 : 0 < Z0) (hZZ : Z0 ≤ Z1) : upperRayM0 Y Z0 ≤ upperRayM0 Y Z1 := by
  have hZ1 : 0 < Z1 := hZ0.trans_le hZZ
  have hpow := Real.rpow_le_rpow hZ0.le hZZ (by norm_num : (0:ℝ)≤13/4)
  have hfrac := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1)
    (Real.rpow_pos_of_pos hZ0 (13/4:ℝ)) hpow
  have hR := add_le_add (le_refl ((39/25:ℝ)/Y^(13/4:ℝ))) hfrac
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hR (by norm_num : -(4/13:ℝ)≤0)

theorem upperRayM0_small_first_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    upperRayM0 a b ≤ upperRayM0 b a := by
  have hb : 0 < b := ha.trans_le hab
  have hp := Real.rpow_le_rpow ha.le hab (by norm_num : (0:ℝ)≤13/4)
  have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1)
    (Real.rpow_pos_of_pos ha (13/4:ℝ)) hp
  have hbase : (39/25:ℝ)/b^(13/4:ℝ)+1/a^(13/4:ℝ) ≤
      (39/25:ℝ)/a^(13/4:ℝ)+1/b^(13/4:ℝ) := by
    simp only [div_eq_mul_inv,one_mul] at hi ⊢
    linarith only [hi]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num : -(4/13:ℝ)≤0)

/-- The complete fixed-sum minimum; the coefficient 1.56 picks the smaller FIRST coordinate. -/
theorem upperRayM0_fixed_sum_min {a b x y : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hax : a ≤ x) (hxb : x ≤ b)
    (hsum : x+y=a+b) : upperRayM0 a b ≤ upperRayM0 x y := by
  have hb : 0 < b := ha.trans_le hab
  by_cases heq : a=b
  · have hx : x=a := by linarith only [hax,hxb,heq]
    have hy : y=b := by linarith only [hsum,hx]
    rw [hx,hy]
  · have hgap : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    let u := (b-x)/(b-a)
    let v := (x-a)/(b-a)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxb) hgap.le
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hax) hgap.le
    have huv : u+v=1 := by
      dsimp only [u,v]
      field_simp
      <;> ring
    have hxx : u*a+v*b=x := by
      dsimp only [u,v]
      field_simp
      <;> ring
    have hyy : u*b+v*a=y := by
      have he : u*b+v*a=a+b-x := by
        dsimp only [u,v]
        field_simp
        <;> ring
      linarith only [he,hsum]
    have hc := upperRayM0_concave_mix ha hb hb ha hu hv huv
    rw [hxx,hyy] at hc
    have hm := mul_le_mul_of_nonneg_left (upperRayM0_small_first_le ha hab) hv
    have hbal := congrArg (fun w : ℝ => w*upperRayM0 a b) huv
    nlinarith only [hc,hm,hbal]

end HlawkaSchatten.AboveExponent.UpperRay
