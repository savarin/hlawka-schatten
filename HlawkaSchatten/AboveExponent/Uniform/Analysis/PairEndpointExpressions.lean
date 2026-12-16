/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Real.Basic

/-! The three cleared endpoint numerators, interpreted over the actual real row. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

noncomputable def pairEndpointA1 (p C0 b Rl B T : ℝ) : ℝ :=
  p * (1 - B) - (p * C0 * T - 2 * (p - 1) * b) * Rl
noncomputable def pairEndpointA2 (kh b L U B T : ℝ) : ℝ :=
  (B - 1 + L) * T - kh * b * U * B
noncomputable def pairEndpointE (p kh b L T : ℝ) : ℝ := p * T - kh * b * (p - L)

end HlawkaSchatten.AboveExponent.Uniform
