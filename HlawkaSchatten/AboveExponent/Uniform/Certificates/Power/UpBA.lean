/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBAChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBABounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBA
open Data.Powers.UpBA (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upBA : ℝ))*analysisValue (Data.approximationCoefficients .upBA) x ≤
      analysisValue (Data.baseCoefficients .upBA) x ^
        (analysisValue (Data.numeratorCoefficients .upBA) x /
          analysisValue (Data.denominatorCoefficients .upBA) x) ∧
    analysisValue (Data.baseCoefficients .upBA) x ^
        (analysisValue (Data.numeratorCoefficients .upBA) x /
          analysisValue (Data.denominatorCoefficients .upBA) x) ≤
      (Data.upperMultiplier .upBA : ℝ)*analysisValue (Data.approximationCoefficients .upBA) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBA
