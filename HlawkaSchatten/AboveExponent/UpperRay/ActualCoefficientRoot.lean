/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.ActualSecant
/-! # The original coefficient-root bound for M0 uses only the actual p-lambda reserve -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- Bernoulli gives the SAME original 1.56 coefficient bound, without a coefficient derivative oracle. -/
theorem sharp_upper_ray_A_root_le {p : ℝ} (hp : (17/4:ℝ) ≤ p) :
    (2-sharpReciprocal p)^(1/(p-1)) ≤ (39/25:ℝ)^(4/13:ℝ) := by
  have hp0 : 0<p := by linarith only [hp]
  have hs0 : 0<p-1 := by linarith only [hp]
  have hl := sharp_upper_ray_reciprocal hp
  have hA0 : 0≤2-sharpReciprocal p := by linarith only [hl.2.2.2]
  have hpl := sharp_upper_ray_p_lambda_gt hp
  let t : ℝ := 4*(p-1)/13
  have ht : 1≤t := by dsimp only [t];linarith only [hp]
  have hlin : 2-sharpReciprocal p ≤ 1+(14/25:ℝ)*t := by
    apply (mul_le_mul_iff_right₀ hp0).mp
    dsimp only [t]
    nlinarith only [hpl,hp,sq_nonneg (p-17/4)]
  have hb := one_add_mul_self_le_rpow_one_add (s:=(14/25:ℝ)) (by norm_num) ht
  have hbase : 1+(14/25:ℝ)=39/25 := by norm_num
  rw [hbase] at hb
  have hb' : 1+(14/25:ℝ)*t ≤ (39/25:ℝ)^t := by
    convert! hb using 1 <;> ring
  have hpow := Real.rpow_le_rpow hA0 (hlin.trans hb') (one_div_pos.mpr hs0).le
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤39/25)] at hpow
  have he : t*(1/(p-1))=(4/13:ℝ) := by dsimp only [t];field_simp [hs0.ne']
  rwa [he] at hpow

end HlawkaSchatten.AboveExponent.UpperRay
