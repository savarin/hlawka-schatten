/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Adapters.ExponentCoordinates

/-! Exact closed largeA subdomain for the unchanged upper cut. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

theorem upper_largeA_exponent_coordinate {p : ℝ} (hp : p ∈ Icc (17 / 5 : ℝ) (17 / 4)) :
    upperExponentCoordinate p ∈ Icc (8 / 25 : ℝ) 1 ∧
      analysisValue Rows.upP (upperExponentCoordinate p) = p := by
  have hbase := upper_exponent_coordinate (show p ∈ Icc (3 : ℝ) (17 / 4) from
    ⟨by linarith only [hp.1], hp.2⟩)
  refine ⟨⟨?_, hbase.1.2⟩, hbase.2⟩
  change (8 / 25 : ℝ) ≤ (p - 3) / (5 / 4)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 4)).mpr
  linarith only [hp.1]

end HlawkaSchatten.AboveExponent.Uniform
