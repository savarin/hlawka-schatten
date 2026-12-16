/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThiChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThiBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThi
open Data.Powers.LoThi (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .loThi : ℝ))*analysisValue (Data.approximationCoefficients .loThi) x ≤
      analysisValue (Data.baseCoefficients .loThi) x ^
        (analysisValue (Data.numeratorCoefficients .loThi) x /
          analysisValue (Data.denominatorCoefficients .loThi) x) ∧
    analysisValue (Data.baseCoefficients .loThi) x ^
        (analysisValue (Data.numeratorCoefficients .loThi) x /
          analysisValue (Data.denominatorCoefficients .loThi) x) ≤
      (Data.upperMultiplier .loThi : ℝ)*analysisValue (Data.approximationCoefficients .loThi) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThi
