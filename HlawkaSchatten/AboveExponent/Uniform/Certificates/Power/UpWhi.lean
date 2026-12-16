/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpWhiChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpWhiBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpWhi
open Data.Powers.UpWhi (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upWhi : ℝ))*analysisValue (Data.approximationCoefficients .upWhi) x ≤
      analysisValue (Data.baseCoefficients .upWhi) x ^
        (analysisValue (Data.numeratorCoefficients .upWhi) x /
          analysisValue (Data.denominatorCoefficients .upWhi) x) ∧
    analysisValue (Data.baseCoefficients .upWhi) x ^
        (analysisValue (Data.numeratorCoefficients .upWhi) x /
          analysisValue (Data.denominatorCoefficients .upWhi) x) ≤
      (Data.upperMultiplier .upWhi : ℝ)*analysisValue (Data.approximationCoefficients .upWhi) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpWhi
