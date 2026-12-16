/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWloChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWloBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWlo
open Data.Powers.LoWlo (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .loWlo : ℝ))*analysisValue (Data.approximationCoefficients .loWlo) x ≤
      analysisValue (Data.baseCoefficients .loWlo) x ^
        (analysisValue (Data.numeratorCoefficients .loWlo) x /
          analysisValue (Data.denominatorCoefficients .loWlo) x) ∧
    analysisValue (Data.baseCoefficients .loWlo) x ^
        (analysisValue (Data.numeratorCoefficients .loWlo) x /
          analysisValue (Data.denominatorCoefficients .loWlo) x) ≤
      (Data.upperMultiplier .loWlo : ℝ)*analysisValue (Data.approximationCoefficients .loWlo) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWlo
