/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness

/-! Proposal positivity is derived from the same paid fields and quantitative approximation bound. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

theorem powerProposal_positive (d : PowerApproxData) (h : d.Checks)
    (hApprox : PolynomialLowerBound d.approximation.coefficients d.approximation.lower)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < (1 - (d.error : ℝ)) * analysisValue d.approximation.coefficients x ∧
      0 < (d.upperMultiplier : ℝ) * analysisValue d.approximation.coefficients x := by
  have hj0 : (0 : ℝ) < (d.approximation.lower : ℝ) :=
    (Rat.cast_pos (K := ℝ)).mpr h.approximation.lower_pos
  have hj : 0 < analysisValue d.approximation.coefficients x := hj0.trans_le (hApprox x hx)
  have he := (Rat.cast_lt (K := ℝ)).mpr h.error_upper
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at he
  have he1 : (d.error : ℝ) < 1 := by linarith only [he]
  have hu : 1 / (1 - (d.error : ℝ)) ≤ (d.upperMultiplier : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one]
      using (Rat.cast_le (K := ℝ)).mpr h.upper_paid
  have hu0 : 0 < (d.upperMultiplier : ℝ) :=
    (one_div_pos.mpr (sub_pos.mpr he1)).trans_le hu
  exact ⟨mul_pos (sub_pos.mpr he1) hj, mul_pos hu0 hj⟩

end HlawkaSchatten.AboveExponent.Uniform
