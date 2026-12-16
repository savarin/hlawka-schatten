/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBaseChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBaseBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBase
open Data.Powers.LoBase (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .loBase : ℝ))*analysisValue (Data.approximationCoefficients .loBase) x ≤
      analysisValue (Data.baseCoefficients .loBase) x ^
        (analysisValue (Data.numeratorCoefficients .loBase) x /
          analysisValue (Data.denominatorCoefficients .loBase) x) ∧
    analysisValue (Data.baseCoefficients .loBase) x ^
        (analysisValue (Data.numeratorCoefficients .loBase) x /
          analysisValue (Data.denominatorCoefficients .loBase) x) ≤
      (Data.upperMultiplier .loBase : ℝ)*analysisValue (Data.approximationCoefficients .loBase) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBase
