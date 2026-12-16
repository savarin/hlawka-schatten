/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRloChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRloBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRlo
open Data.Powers.UpRlo (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .upRlo : ℝ))*analysisValue (Data.approximationCoefficients .upRlo) x ≤
      analysisValue (Data.baseCoefficients .upRlo) x ^
        (analysisValue (Data.numeratorCoefficients .upRlo) x /
          analysisValue (Data.denominatorCoefficients .upRlo) x) ∧
    analysisValue (Data.baseCoefficients .upRlo) x ^
        (analysisValue (Data.numeratorCoefficients .upRlo) x /
          analysisValue (Data.denominatorCoefficients .upRlo) x) ≤
      (Data.upperMultiplier .upRlo : ℝ)*analysisValue (Data.approximationCoefficients .upRlo) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpRlo
