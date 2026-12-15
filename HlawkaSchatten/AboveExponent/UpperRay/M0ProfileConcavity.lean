/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.ActualM0
public import Mathlib.Analysis.Convex.Deriv
/-! # Original M0 profile: exact derivative and concavity on its positive domain -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def upperRayM0Profile (x : ℝ) : ℝ :=
  x*((39/25:ℝ)+x^(13/4:ℝ))^(-(4/13:ℝ))

theorem upperRayM0Profile_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt upperRayM0Profile
      ((39/25:ℝ)*((39/25:ℝ)+x^(13/4:ℝ))^(-(17/13:ℝ))) x := by
  let B := (39/25:ℝ)+x^(13/4:ℝ)
  have hB : 0 < B := by dsimp only [B];positivity
  have hp := (hasDerivAt_id x).rpow_const (p:=(13/4:ℝ)) (Or.inl hx.ne')
  have hbase := (hasDerivAt_const x (39/25:ℝ)).add hp
  have hraw := (hasDerivAt_id x).mul
    (hbase.rpow_const (p:=(-(4/13:ℝ))) (Or.inl hB.ne'))
  have he1 : B^(-(4/13:ℝ))=B*B^(-(17/13:ℝ)) := by
    calc
      _ = B^((1:ℝ)+(-(17/13:ℝ))) := by norm_num
      _ = B^(1:ℝ)*B^(-(17/13:ℝ)) := Real.rpow_add hB _ _
      _ = _ := by rw [Real.rpow_one]
  have he2 : x*x^(9/4:ℝ)=x^(13/4:ℝ) := by
    calc
      _ = x^(1:ℝ)*x^(9/4:ℝ) := by rw [Real.rpow_one]
      _ = x^((1:ℝ)+(9/4:ℝ)) := (Real.rpow_add hx _ _).symm
      _ = _ := by norm_num
  have he3 := congrArg (fun u : ℝ => u*B^(-(17/13:ℝ))) he2
  convert! hraw using 1
  dsimp only [id_eq]
  norm_num
  change (39/25:ℝ)*B^(-(17/13:ℝ))=
    B^(-(4/13:ℝ))+ -(x*((13/4:ℝ)*x^(9/4:ℝ)*(4/13:ℝ)*B^(-(17/13:ℝ))))
  rw [he1]
  dsimp only [B] at he3 ⊢
  nlinarith only [he3]

theorem upperRayM0Profile_concave : ConcaveOn ℝ (Ioi 0) upperRayM0Profile := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi (0:ℝ))
  · intro x hx
    exact (upperRayM0Profile_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (upperRayM0Profile_hasDerivAt (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx0 : 0 < x := interior_subset hx
    have hy0 : 0 < y := interior_subset hy
    rw [(upperRayM0Profile_hasDerivAt (interior_subset hx)).deriv,
      (upperRayM0Profile_hasDerivAt (interior_subset hy)).deriv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤39/25)
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · exact add_le_add (le_refl (39/25:ℝ))
        (Real.rpow_le_rpow hx0.le hxy (by norm_num : (0:ℝ)≤13/4))
    · norm_num

/-- The algebraic profile is exactly the original M0 at second coordinate one. -/
theorem upperRayM0Profile_eq {x : ℝ} (hx : 0 < x) : upperRayM0Profile x=upperRayM0 x 1 := by
  have hxpow : x^(13/4:ℝ)≠0 := (Real.rpow_pos_of_pos hx _).ne'
  have he : (39/25:ℝ)/x^(13/4:ℝ)+1=((39/25:ℝ)+x^(13/4:ℝ))/x^(13/4:ℝ) := by
    field_simp
  unfold upperRayM0 upperRayM0Profile
  rw [Real.one_rpow,div_one,he,Real.div_rpow (by positivity) (Real.rpow_nonneg hx.le _),
    ←Real.rpow_mul hx.le]
  norm_num
  rw [Real.rpow_neg_one,div_inv_eq_mul]
  ring

/-- The true positive perspective, with no smoothness premise at a zero denominator. -/
theorem upperRayM0_eq_perspective {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z) :
    upperRayM0 Y Z=Z*upperRayM0Profile (Y/Z) := by
  rw [upperRayM0Profile_eq (div_pos hY hZ)]
  have h := upperRayM0_positive_homogeneous hZ (div_pos hY hZ) (by norm_num : (0:ℝ)<1)
  simpa only [mul_one,mul_div_cancel₀ Y hZ.ne'] using h

end HlawkaSchatten.AboveExponent.UpperRay
