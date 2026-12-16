/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThreeChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThreeBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThree
open Data.Powers.LoThree (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .loThree : ℝ))*analysisValue (Data.approximationCoefficients .loThree) x ≤
      analysisValue (Data.baseCoefficients .loThree) x ^
        (analysisValue (Data.numeratorCoefficients .loThree) x /
          analysisValue (Data.denominatorCoefficients .loThree) x) ∧
    analysisValue (Data.baseCoefficients .loThree) x ^
        (analysisValue (Data.numeratorCoefficients .loThree) x /
          analysisValue (Data.denominatorCoefficients .loThree) x) ≤
      (Data.upperMultiplier .loThree : ℝ)*analysisValue (Data.approximationCoefficients .loThree) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThree
