/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.ReciprocalPowerNorm
public import HlawkaSchatten.AboveExponent.UpperRay.ActualPrincipalPairBound
public import HlawkaSchatten.AboveExponent.UpperRay.ActualCoefficientRoot
/-! # The original actual M0 pair-length bound and its fixed-S0 consequence -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def upperRayM0 (Y Z : ℝ) : ℝ :=
  ((39/25:ℝ)/Y^(13/4:ℝ)+1/Z^(13/4:ℝ))^(-(4/13:ℝ))

/-- The complete original equation7, retaining the actual SAME other-input sum and chosen input. -/
theorem actual_upper_ray_M0_pair {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) :
    upperRayM0 ((∑ j,lpNorm p (X.inputs j))-lpNorm p (X.inputs i))
      (1+lpNorm p (X.inputs i)) ≤ lpNorm p (stationarityPair X.inputs i) := by
  have htri := (actual_upper_ray_pair_triangle hp X i).trans (min_le_right _ _)
  have hY : 0 < (∑ j,lpNorm p (X.inputs j))-lpNorm p (X.inputs i) := by
    simpa only [Fin.sum_univ_three,inputSizeSum] using (X.pair_pos i).trans_le htri
  have hZ : 0 < 1+lpNorm p (X.inputs i) := by linarith only [X.input_pos i]
  have hl := sharp_upper_ray_reciprocal hp
  have hA : 0 < 2-sharpReciprocal p := by linarith only [hl.2.2.2]
  have hcoef : (2-sharpReciprocal p)^(1/(p-1)) ≤ (39/25:ℝ)^(1/(13/4:ℝ)) := by
    simpa only [show (1:ℝ)/(13/4)=4/13 by norm_num] using sharp_upper_ray_A_root_le hp
  have h := reciprocal_two_power_lower (by norm_num : (0:ℝ)<13/4)
    (by linarith only [hp] : (13/4:ℝ)≤p-1) hA (by norm_num : (0:ℝ)<39/25) hY hZ hcoef
  have hM : upperRayM0 ((∑ j,lpNorm p (X.inputs j))-lpNorm p (X.inputs i))
      (1+lpNorm p (X.inputs i)) ≤
      ((2-sharpReciprocal p)/((∑ j,lpNorm p (X.inputs j))-lpNorm p (X.inputs i))^(p-1)+
        1/(1+lpNorm p (X.inputs i))^(p-1))^(-(1/(p-1))) := by
    simpa only [upperRayM0,show (1:ℝ)/(13/4)=4/13 by norm_num] using h
  exact hM.trans (actual_upper_ray_principal_pair_bound hp X i)

theorem upperRayM0_mono_first {Y0 Y1 Z : ℝ}
    (hY0 : 0 < Y0) (hYY : Y0 ≤ Y1) (hZ : 0 < Z) : upperRayM0 Y0 Z ≤ upperRayM0 Y1 Z := by
  have hY1 : 0 < Y1 := hY0.trans_le hYY
  have hpow := Real.rpow_le_rpow hY0.le hYY (by norm_num : (0:ℝ)≤13/4)
  have hfrac := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤39/25)
    (Real.rpow_pos_of_pos hY0 (13/4:ℝ)) hpow
  have hR := add_le_add hfrac (le_refl (1/Z^(13/4:ℝ)))
  have hpos : 0 < (39/25:ℝ)/Y1^(13/4:ℝ)+1/Z^(13/4:ℝ) := by positivity
  exact Real.rpow_le_rpow_of_nonpos hpos hR (by norm_num : -(4/13:ℝ)≤0)

/-- L(ni)=M0(S0-ni,1+ni) is an actual consequence, with original S0=1.66. -/
theorem actual_upper_ray_L_pair {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) :
    upperRayM0 ((83/50:ℝ)-lpNorm p (X.inputs i)) (1+lpNorm p (X.inputs i)) ≤
      lpNorm p (stationarityPair X.inputs i) := by
  have h0 : 0 < (83/50:ℝ)-lpNorm p (X.inputs i) := by linarith only [X.input_le_one i]
  have hsum := actual_upper_ray_sum_gt hp X
  have hYY : (83/50:ℝ)-lpNorm p (X.inputs i) ≤
      (∑ j,lpNorm p (X.inputs j))-lpNorm p (X.inputs i) := by
    simpa only [Fin.sum_univ_three,inputSizeSum] using sub_le_sub_right hsum.le (lpNorm p (X.inputs i))
  have hZ : 0 < 1+lpNorm p (X.inputs i) := by linarith only [X.input_pos i]
  exact (upperRayM0_mono_first h0 hYY hZ).trans (actual_upper_ray_M0_pair hp X i)

theorem upperRayM0_positive_homogeneous {c Y Z : ℝ}
    (hc : 0 < c) (hY : 0 < Y) (hZ : 0 < Z) : upperRayM0 (c*Y) (c*Z)=c*upperRayM0 Y Z := by
  have hbase : (39/25:ℝ)/(c*Y)^(13/4:ℝ)+1/(c*Z)^(13/4:ℝ) =
      ((39/25:ℝ)/Y^(13/4:ℝ)+1/Z^(13/4:ℝ))/c^(13/4:ℝ) := by
    rw [Real.mul_rpow hc.le hY.le,Real.mul_rpow hc.le hZ.le]
    ring
  unfold upperRayM0
  rw [hbase,Real.div_rpow (by positivity : (0:ℝ)≤(39/25:ℝ)/Y^(13/4:ℝ)+1/Z^(13/4:ℝ))
    (Real.rpow_nonneg hc.le _),←Real.rpow_mul hc.le]
  norm_num <;> rw [Real.rpow_neg_one,div_inv_eq_mul] <;> ring

end HlawkaSchatten.AboveExponent.UpperRay
