/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBQChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBQBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBQ
open Data.Powers.LoBQ (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .loBQ : ℝ))*analysisValue (Data.approximationCoefficients .loBQ) x ≤
      analysisValue (Data.baseCoefficients .loBQ) x ^
        (analysisValue (Data.numeratorCoefficients .loBQ) x /
          analysisValue (Data.denominatorCoefficients .loBQ) x) ∧
    analysisValue (Data.baseCoefficients .loBQ) x ^
        (analysisValue (Data.numeratorCoefficients .loBQ) x /
          analysisValue (Data.denominatorCoefficients .loBQ) x) ≤
      (Data.upperMultiplier .loBQ : ℝ)*analysisValue (Data.approximationCoefficients .loBQ) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBQ
