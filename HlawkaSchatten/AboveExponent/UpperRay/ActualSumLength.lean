/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SumLengthCorrection
public import HlawkaSchatten.AboveExponent.UpperRay.ActualSecant
/-! # The original strict actual input-sum and excess reserves on the closed upper ray -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The original 50/83 cut beats the fixed-trial ceiling uniformly, without an exponent mesh. -/
theorem popoviciu_secant_sum_cut {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    (2121/1000:ℝ)*FixedTrial.base p < popoviciuSecant p (50/83:ℝ) := by
  have hp0 : 0<p := by linarith only [hp]
  have hanti := sumLengthCorrection_antitone (le_refl (17/4:ℝ)) hp hp
  have hfix : (2121/1000:ℝ)<(1-sumLengthCorrection (17/4:ℝ))/(1-50/83:ℝ) := by
    simpa only [sumLengthCorrection,show (1:ℝ)/(17/4)=4/17 by norm_num] using fixed_sum_length_comparison
  have hd := div_le_div_of_nonneg_right (sub_le_sub_left hanti 1)
    (by norm_num : (0:ℝ)≤1-50/83)
  have hstrict := mul_lt_mul_of_pos_left (hfix.trans_le hd) (FixedTrial.base_pos hp0)
  have hlo := popoviciu_secant_tangent (by linarith only [hp] : 1≤p)
    (by norm_num : (0:ℝ)≤50/83) (by norm_num : (50/83:ℝ)<1)
  change FixedTrial.base p*(1-sumLengthCorrection p)/(1-50/83:ℝ) ≤
    popoviciuSecant p (50/83:ℝ) at hlo
  have hm : (2121/1000:ℝ)*FixedTrial.base p <
      FixedTrial.base p*(1-sumLengthCorrection p)/(1-50/83:ℝ) := by
    convert! hstrict using 1 <;> ring
  exact hm.trans_le hlo

/-- Original equation5's SAME actual input sum is strictly above 1.66 on ALL p>=17/4. -/
theorem actual_upper_ray_sum_gt {p : ℝ} (hp : (17/4:ℝ) ≤ p) (Y : SharpTriple p) :
    (83/50:ℝ) < inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
  let S := inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  have hS : 1<S := Y.input_sum_gt_one
  have hS0 : 0<S := zero_lt_one.trans hS
  have hz : 1/S<1 := (div_lt_one hS0).mpr hS
  by_contra hnot
  have hsmall : S≤83/50 := le_of_not_gt hnot
  have hi : (50/83:ℝ)≤1/S := by
    have h := one_div_le_one_div_of_le hS0 hsmall
    norm_num at h
    simpa only [one_div] using h
  have hmono := popoviciu_secant_monotone (by linarith only [hp] : 1≤p)
    (show (50/83:ℝ)∈Set.Ico 0 1 by norm_num)
    (show 1/S∈Set.Ico 0 1 from ⟨(one_div_pos.mpr hS0).le,hz⟩) hi
  have hstrict := popoviciu_secant_sum_cut hp
  have hactual := actual_sharp_secant hp Y
  have htrial := (sharpReciprocal_le_reciprocalCyclic (by linarith only [hp] : 1<p)).trans
    (FixedTrial.inverse_cyclic_le_scaled_base hp)
  change sharpReciprocal p≤(2121/1000:ℝ)*FixedTrial.base p at htrial
  change popoviciuSecant p (1/S)≤sharpReciprocal p at hactual
  exact (not_lt_of_ge (hmono.trans (hactual.trans htrial))) hstrict

/-- The original physical excess m has its strict .238 reserve; no stationarity signs are needed. -/
theorem actual_upper_ray_excess_gt {p : ℝ} (hp : (17/4:ℝ) ≤ p) (Y : SharpTriple p) :
    (119/500:ℝ)<(1-sharpReciprocal p)*
      (inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)-1) := by
  have hl := sharp_upper_ray_reciprocal hp
  have hc : (361/1000:ℝ)<1-sharpReciprocal p := by linarith only [hl.2.1,hl.2.2.1]
  have hs := actual_upper_ray_sum_gt hp Y
  have hs' : (33/50:ℝ) < inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)-1 := by
    linarith only [hs]
  calc
    (119/500:ℝ)<(361/1000:ℝ)*(33/50:ℝ) := by norm_num
    _ < (1-sharpReciprocal p)*(33/50:ℝ) := mul_lt_mul_of_pos_right hc (by norm_num)
    _ < _ := mul_lt_mul_of_pos_left hs' (by linarith only [hc])

end HlawkaSchatten.AboveExponent.UpperRay
