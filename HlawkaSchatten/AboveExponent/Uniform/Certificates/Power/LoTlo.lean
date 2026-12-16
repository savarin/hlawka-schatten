/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTloChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTloBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTlo
open Data.Powers.LoTlo (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .loTlo : ℝ))*analysisValue (Data.approximationCoefficients .loTlo) x ≤
      analysisValue (Data.baseCoefficients .loTlo) x ^
        (analysisValue (Data.numeratorCoefficients .loTlo) x /
          analysisValue (Data.denominatorCoefficients .loTlo) x) ∧
    analysisValue (Data.baseCoefficients .loTlo) x ^
        (analysisValue (Data.numeratorCoefficients .loTlo) x /
          analysisValue (Data.denominatorCoefficients .loTlo) x) ≤
      (Data.upperMultiplier .loTlo : ℝ)*analysisValue (Data.approximationCoefficients .loTlo) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTlo
