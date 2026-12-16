/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWhiChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWhiBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWhi
open Data.Powers.LoWhi (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .loWhi : ℝ))*analysisValue (Data.approximationCoefficients .loWhi) x ≤
      analysisValue (Data.baseCoefficients .loWhi) x ^
        (analysisValue (Data.numeratorCoefficients .loWhi) x /
          analysisValue (Data.denominatorCoefficients .loWhi) x) ∧
    analysisValue (Data.baseCoefficients .loWhi) x ^
        (analysisValue (Data.numeratorCoefficients .loWhi) x /
          analysisValue (Data.denominatorCoefficients .loWhi) x) ≤
      (Data.upperMultiplier .loWhi : ℝ)*analysisValue (Data.approximationCoefficients .loWhi) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWhi
