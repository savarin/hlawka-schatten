/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBVChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBVBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBV
open Data.Powers.LoBV (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .loBV : ℝ))*analysisValue (Data.approximationCoefficients .loBV) x ≤
      analysisValue (Data.baseCoefficients .loBV) x ^
        (analysisValue (Data.numeratorCoefficients .loBV) x /
          analysisValue (Data.denominatorCoefficients .loBV) x) ∧
    analysisValue (Data.baseCoefficients .loBV) x ^
        (analysisValue (Data.numeratorCoefficients .loBV) x /
          analysisValue (Data.denominatorCoefficients .loBV) x) ≤
      (Data.upperMultiplier .loBV : ℝ)*analysisValue (Data.approximationCoefficients .loBV) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBV
