/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoVChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoVBounds
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PowerSoundness
/-! Actual authored power enclosure. The public root assumes only its closed interval. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoV
open Data.Powers.LoV (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem enclosure {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1-(Data.errorConstant .loV : ℝ))*analysisValue (Data.approximationCoefficients .loV) x ≤
      analysisValue (Data.baseCoefficients .loV) x ^
        (analysisValue (Data.numeratorCoefficients .loV) x /
          analysisValue (Data.denominatorCoefficients .loV) x) ∧
    analysisValue (Data.baseCoefficients .loV) x ^
        (analysisValue (Data.numeratorCoefficients .loV) x /
          analysisValue (Data.denominatorCoefficients .loV) x) ≤
      (Data.upperMultiplier .loV : ℝ)*analysisValue (Data.approximationCoefficients .loV) x := by
  exact PowerApproxData.enclosure data checks base_lower approximation_lower denominator_lower hx
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoV
