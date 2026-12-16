/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpQBetaChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpQBetaBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpQBeta
open Data.Powers.UpQBeta (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upQBeta : ℝ))*analysisValue (Data.approximationCoefficients .upQBeta) x ≤
      analysisValue (Data.baseCoefficients .upQBeta) x ^
        (analysisValue (Data.numeratorCoefficients .upQBeta) x /
          analysisValue (Data.denominatorCoefficients .upQBeta) x) ∧
    analysisValue (Data.baseCoefficients .upQBeta) x ^
        (analysisValue (Data.numeratorCoefficients .upQBeta) x /
          analysisValue (Data.denominatorCoefficients .upQBeta) x) ≤
      (Data.upperMultiplier .upQBeta : ℝ)*analysisValue (Data.approximationCoefficients .upQBeta) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpQBeta
