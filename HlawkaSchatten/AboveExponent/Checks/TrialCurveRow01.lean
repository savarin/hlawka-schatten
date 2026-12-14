/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.TrialCurveData

/-! # The original curve trial at knot part (0, 1) -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Exact integer power comparisons use the bounded driver's wall-clock limit.
/-- Only this original row's eight root fences and three coefficient signs. -/
theorem curveTrialTable_row01 :
    curveRowCheck 0 1 (curveTrialTable 0 1) = true := by
  decide +kernel

end HlawkaSchatten.AboveExponent
