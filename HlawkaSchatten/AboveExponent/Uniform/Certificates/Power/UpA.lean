/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpAChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpABounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpA
open Data.Powers.UpA (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upA : ℝ))*analysisValue (Data.approximationCoefficients .upA) x ≤
      analysisValue (Data.baseCoefficients .upA) x ^
        (analysisValue (Data.numeratorCoefficients .upA) x /
          analysisValue (Data.denominatorCoefficients .upA) x) ∧
    analysisValue (Data.baseCoefficients .upA) x ^
        (analysisValue (Data.numeratorCoefficients .upA) x /
          analysisValue (Data.denominatorCoefficients .upA) x) ≤
      (Data.upperMultiplier .upA : ℝ)*analysisValue (Data.approximationCoefficients .upA) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpA
