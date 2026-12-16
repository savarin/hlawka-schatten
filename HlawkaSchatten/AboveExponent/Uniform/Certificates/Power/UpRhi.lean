/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRhiChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRhiBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRhi
open Data.Powers.UpRhi (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upRhi : ℝ))*analysisValue (Data.approximationCoefficients .upRhi) x ≤
      analysisValue (Data.baseCoefficients .upRhi) x ^
        (analysisValue (Data.numeratorCoefficients .upRhi) x /
          analysisValue (Data.denominatorCoefficients .upRhi) x) ∧
    analysisValue (Data.baseCoefficients .upRhi) x ^
        (analysisValue (Data.numeratorCoefficients .upRhi) x /
          analysisValue (Data.denominatorCoefficients .upRhi) x) ≤
      (Data.upperMultiplier .upRhi : ℝ)*analysisValue (Data.approximationCoefficients .upRhi) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRhi
