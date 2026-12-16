/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpVChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpVBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpV
open Data.Powers.UpV (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upV : ℝ))*analysisValue (Data.approximationCoefficients .upV) x ≤
      analysisValue (Data.baseCoefficients .upV) x ^
        (analysisValue (Data.numeratorCoefficients .upV) x /
          analysisValue (Data.denominatorCoefficients .upV) x) ∧
    analysisValue (Data.baseCoefficients .upV) x ^
        (analysisValue (Data.numeratorCoefficients .upV) x /
          analysisValue (Data.denominatorCoefficients .upV) x) ≤
      (Data.upperMultiplier .upV : ℝ)*analysisValue (Data.approximationCoefficients .upV) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpV
