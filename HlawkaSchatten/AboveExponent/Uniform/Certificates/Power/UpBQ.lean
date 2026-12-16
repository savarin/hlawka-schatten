/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBQChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBQBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBQ
open Data.Powers.UpBQ (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upBQ : ℝ))*analysisValue (Data.approximationCoefficients .upBQ) x ≤
      analysisValue (Data.baseCoefficients .upBQ) x ^
        (analysisValue (Data.numeratorCoefficients .upBQ) x /
          analysisValue (Data.denominatorCoefficients .upBQ) x) ∧
    analysisValue (Data.baseCoefficients .upBQ) x ^
        (analysisValue (Data.numeratorCoefficients .upBQ) x /
          analysisValue (Data.denominatorCoefficients .upBQ) x) ≤
      (Data.upperMultiplier .upBQ : ℝ)*analysisValue (Data.approximationCoefficients .upBQ) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBQ
