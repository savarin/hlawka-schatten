/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTwoChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTwoBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTwo
open Data.Powers.UpTwo (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upTwo : ℝ))*analysisValue (Data.approximationCoefficients .upTwo) x ≤
      analysisValue (Data.baseCoefficients .upTwo) x ^
        (analysisValue (Data.numeratorCoefficients .upTwo) x /
          analysisValue (Data.denominatorCoefficients .upTwo) x) ∧
    analysisValue (Data.baseCoefficients .upTwo) x ^
        (analysisValue (Data.numeratorCoefficients .upTwo) x /
          analysisValue (Data.denominatorCoefficients .upTwo) x) ≤
      (Data.upperMultiplier .upTwo : ℝ)*analysisValue (Data.approximationCoefficients .upTwo) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTwo
