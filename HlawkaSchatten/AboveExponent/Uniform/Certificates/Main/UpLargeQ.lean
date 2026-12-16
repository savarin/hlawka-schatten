/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplitBindings
/-! The original strict sign via two low-degree facts and real composition; no expanded-product check. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpLargeQ
theorem positive {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (Data.mainCoefficients .upLargeQ) x := by
  exact Certificates.PairSplitBindings.positive .upQ hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpLargeQ
