/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTwoChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTwoBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTwo
open Data.Powers.LoTwo (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .loTwo : ℝ))*analysisValue (Data.approximationCoefficients .loTwo) x ≤
      analysisValue (Data.baseCoefficients .loTwo) x ^
        (analysisValue (Data.numeratorCoefficients .loTwo) x /
          analysisValue (Data.denominatorCoefficients .loTwo) x) ∧
    analysisValue (Data.baseCoefficients .loTwo) x ^
        (analysisValue (Data.numeratorCoefficients .loTwo) x /
          analysisValue (Data.denominatorCoefficients .loTwo) x) ≤
      (Data.upperMultiplier .loTwo : ℝ)*analysisValue (Data.approximationCoefficients .loTwo) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTwo
