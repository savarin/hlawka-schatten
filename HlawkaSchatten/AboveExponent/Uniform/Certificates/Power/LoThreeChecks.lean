/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.Powers.LoThree
/-! Every concrete finite field is proved explicitly by the kernel. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThree
open Data.Powers.LoThree (data)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem base_anchor_checks : data.base.anchor.Checks := by
  exact {
    argument_pos := by decide +kernel
    reduced_lower := by decide +kernel
    reduced_upper := by decide +kernel
    lower_paid := by decide +kernel
    upper_paid := by decide +kernel
  }
theorem base_checks : data.base.Checks := by
  exact {
    anchor := base_anchor_checks
    midpoint := by decide +kernel
    lower_pos := by decide +kernel
    error_nonneg := by decide +kernel
    residual_nonneg := by decide +kernel
    residual_identity := by decide +kernel
    residual_norm := by decide +kernel
    center_lower := by decide +kernel
    center_upper := by decide +kernel
    error_paid := by decide +kernel
  }
theorem approximation_anchor_checks : data.approximation.anchor.Checks := by
  exact {
    argument_pos := by decide +kernel
    reduced_lower := by decide +kernel
    reduced_upper := by decide +kernel
    lower_paid := by decide +kernel
    upper_paid := by decide +kernel
  }
theorem approximation_checks : data.approximation.Checks := by
  exact {
    anchor := approximation_anchor_checks
    midpoint := by decide +kernel
    lower_pos := by decide +kernel
    error_nonneg := by decide +kernel
    residual_nonneg := by decide +kernel
    residual_identity := by decide +kernel
    residual_norm := by decide +kernel
    center_lower := by decide +kernel
    center_upper := by decide +kernel
    error_paid := by decide +kernel
  }
theorem checks : data.Checks := by
  exact {
    base := base_checks
    approximation := approximation_checks
    denominator_pos := by decide +kernel
    numerator_identity := by decide +kernel
    denominator_identity := by decide +kernel
    numerator_norm := by decide +kernel
    denominator_norm := by decide +kernel
    residual_nonneg := by decide +kernel
    residual_identity := by decide +kernel
    residual_norm := by decide +kernel
    error_nonneg := by decide +kernel
    error_upper := by decide +kernel
    error_paid := by decide +kernel
    upper_paid := by decide +kernel
  }
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThree
