/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpThreeChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpThreeBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpThree
open Data.Powers.UpThree (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upThree : ℝ))*analysisValue (Data.approximationCoefficients .upThree) x ≤
      analysisValue (Data.baseCoefficients .upThree) x ^
        (analysisValue (Data.numeratorCoefficients .upThree) x /
          analysisValue (Data.denominatorCoefficients .upThree) x) ∧
    analysisValue (Data.baseCoefficients .upThree) x ^
        (analysisValue (Data.numeratorCoefficients .upThree) x /
          analysisValue (Data.denominatorCoefficients .upThree) x) ≤
      (Data.upperMultiplier .upThree : ℝ)*analysisValue (Data.approximationCoefficients .upThree) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpThree
