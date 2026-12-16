/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBVChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBVBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBV
open Data.Powers.UpBV (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upBV : ℝ))*analysisValue (Data.approximationCoefficients .upBV) x ≤
      analysisValue (Data.baseCoefficients .upBV) x ^
        (analysisValue (Data.numeratorCoefficients .upBV) x /
          analysisValue (Data.denominatorCoefficients .upBV) x) ∧
    analysisValue (Data.baseCoefficients .upBV) x ^
        (analysisValue (Data.numeratorCoefficients .upBV) x /
          analysisValue (Data.denominatorCoefficients .upBV) x) ≤
      (Data.upperMultiplier .upBV : ℝ)*analysisValue (Data.approximationCoefficients .upBV) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBV
