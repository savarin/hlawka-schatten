/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SharpBase
public import HlawkaSchatten.AboveExponent.UpperRay.PopoviciuSecant
public import HlawkaSchatten.AboveExponent.UpperRay.PopoviciuScaleV4
public import HlawkaSchatten.AboveExponent.UpperRay.PopoviciuAnchorsV2
public import HlawkaSchatten.AboveExponent.Reduction.SharpReciprocalHalf
/-! # The actual sharp triple satisfies the original secant and p-lambda lower reserve -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The SAME actual quartet supplies G(1/S)<=lambda with no finite-band or cyclic-quartet premise. -/
theorem actual_sharp_secant {p : ℝ} (hp : (17/4:ℝ) ≤ p) (Y : SharpTriple p) :
    popoviciuSecant p (1/inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)) ≤
      sharpReciprocal p := by
  let S := inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  let P := pairSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  have hp1 : 1<p := by linarith only [hp]
  have hp0 : 0<p := zero_lt_one.trans hp1
  have hS : 1<S := Y.input_sum_gt_one
  have hS0 : 0<S := zero_lt_one.trans hS
  have hn (i : Fin 3) : Y.inputs i ≠ 0 := by
    intro h
    have hh := Y.input_pos i
    rw [h,lpNorm_zero hp0] at hh
    exact (lt_irrefl 0) hh
  have ht : lpNorm p (Y.inputs 0+Y.inputs 1+Y.inputs 2)=1 := by
    simpa only [stationarityTotal,Fin.sum_univ_three] using Y.total_one
  have he := pair_sum_div_input_le_envelope hp1 (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
    (hn 0) (hn 1) (hn 2)
  rw [ht] at he
  change P/S ≤ 2*scalarEnvelopeRoot p (1/S) at he
  have heP := (div_le_iff₀ hS0).mp he
  have hc : P=(2-sharpReciprocal p)*S+sharpReciprocal p := by
    have h := Y.cost_eq
    rw [Y.total_one,mul_one] at h
    exact h
  have hz : 1/S<1 := (div_lt_one hS0).mpr hS
  change 2*(1-scalarEnvelopeRoot p (1/S))/(1-1/S) ≤ sharpReciprocal p
  apply (div_le_iff₀ (sub_pos.mpr hz)).mpr
  apply (mul_le_mul_iff_right₀ hS0).mp
  have hi : S*(sharpReciprocal p*(1-1/S))=sharpReciprocal p*(S-1) := by
    field_simp [hS0.ne']
  rw [hi]
  nlinarith only [heP,hc]

/-- The original all-ray p-lambda reserve is an actual consequence, with a strict margin at the closed endpoint. -/
theorem sharp_upper_ray_p_lambda_gt {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    (47/25:ℝ)<p*sharpReciprocal p := by
  obtain ⟨Y⟩ := sharp_upper_ray_nonempty hp
  let S := inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  have hp0 : 0<p := by linarith only [hp]
  have hp1 : 1≤p := by linarith only [hp]
  have hS0 : 0<S := zero_lt_one.trans Y.input_sum_gt_one
  have hS3 : S≤3 := sharp_upper_ray_sum_le_three Y
  have hz : 1/S<1 := (div_lt_one hS0).mpr Y.input_sum_gt_one
  have h13 : (1/3:ℝ)≤1/S := one_div_le_one_div_of_le hS0 hS3
  have hmono := popoviciu_secant_monotone hp1
    (show (1/3:ℝ)∈Set.Ico 0 1 by norm_num)
    (show 1/S∈Set.Ico 0 1 from ⟨(one_div_pos.mpr hS0).le,hz⟩) h13
  have hactual := actual_sharp_secant hp Y
  have hG : popoviciuSecant p (1/3:ℝ) ≤ sharpReciprocal p := hmono.trans hactual
  have hlo := popoviciu_secant_log_lower hp1 (by norm_num : (0:ℝ)≤1/3)
    (by norm_num : (1/3:ℝ)<1)
  have hpow0 : (1/3:ℝ)^p ≤ (1/3:ℝ)^(17/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
  have hpow1 : (1/3:ℝ)^(17/4:ℝ)≤1/100 := by
    simpa only [Real.rpow_neg_eq_inv_rpow,show (3:ℝ)⁻¹=(1/3:ℝ) by norm_num]
      using fixed_third_power_upper
  have hlog : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hfrac : (1/3:ℝ)^p/Real.log 2 ≤ (1/100:ℝ)/(69/100:ℝ) := by
    exact (div_le_div_of_nonneg_right (hpow0.trans hpow1) hlog.le).trans
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1/100)
        (by norm_num : (0:ℝ)<69/100) log_two_gt_069.le)
  let c : ℝ := (3/2:ℝ)*(1-(1/100:ℝ)/(69/100:ℝ))
  have hc0 : 0≤c := by norm_num [c]
  have hcoarse : FixedTrial.base p*c ≤ sharpReciprocal p := by
    have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left hfrac 1) (FixedTrial.base_pos hp0).le
    have hd := div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ)≤1-1/3)
    have hh := hd.trans (hlo.trans hG)
    convert! hh using 1 <;> dsimp only [c] <;> ring
  have hscale := popoviciu_p_scale_mono (by norm_num : (0:ℝ)<17/4) hp
  have hb : (1279/1000:ℝ)≤p*FixedTrial.base p := by
    have h0 := fixed_popoviciu_p_baseline
    dsimp only [FixedTrial.base]
    nlinarith only [hscale,h0]
  calc
    (47/25:ℝ)<(1279/1000:ℝ)*c := by
      simpa only [c,mul_assoc] using fixed_p_lambda_reserve
    _ ≤ (p*FixedTrial.base p)*c := mul_le_mul_of_nonneg_right hb hc0
    _ = p*(FixedTrial.base p*c) := by ring
    _ ≤ p*sharpReciprocal p := mul_le_mul_of_nonneg_left hcoarse hp0.le

end HlawkaSchatten.AboveExponent.UpperRay
