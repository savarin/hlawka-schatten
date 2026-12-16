/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpQChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpQBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpQ
open Data.Powers.UpQ (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upQ : ℝ))*analysisValue (Data.approximationCoefficients .upQ) x ≤
      analysisValue (Data.baseCoefficients .upQ) x ^
        (analysisValue (Data.numeratorCoefficients .upQ) x /
          analysisValue (Data.denominatorCoefficients .upQ) x) ∧
    analysisValue (Data.baseCoefficients .upQ) x ^
        (analysisValue (Data.numeratorCoefficients .upQ) x /
          analysisValue (Data.denominatorCoefficients .upQ) x) ≤
      (Data.upperMultiplier .upQ : ℝ)*analysisValue (Data.approximationCoefficients .upQ) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpQ
