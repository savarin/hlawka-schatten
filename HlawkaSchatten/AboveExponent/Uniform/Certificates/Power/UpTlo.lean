/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTloChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTloBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTlo
open Data.Powers.UpTlo (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upTlo : ℝ))*analysisValue (Data.approximationCoefficients .upTlo) x ≤
      analysisValue (Data.baseCoefficients .upTlo) x ^
        (analysisValue (Data.numeratorCoefficients .upTlo) x /
          analysisValue (Data.denominatorCoefficients .upTlo) x) ∧
    analysisValue (Data.baseCoefficients .upTlo) x ^
        (analysisValue (Data.numeratorCoefficients .upTlo) x /
          analysisValue (Data.denominatorCoefficients .upTlo) x) ≤
      (Data.upperMultiplier .upTlo : ℝ)*analysisValue (Data.approximationCoefficients .upTlo) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTlo
