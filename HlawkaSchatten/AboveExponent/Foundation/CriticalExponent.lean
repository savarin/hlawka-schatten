/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The critical exponent lies above two

The inequality `(3 / 2)² < 3` gives `2 log (3 / 2) < log 3`.
The logarithm in the denominator is positive, so the critical ratio is
greater than two. This supplies the range needed by the norm calculus.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

/-- The critical real exponent of Hlawka's inequality. -/
noncomputable def criticalExponent : ℝ := Real.log 3 / Real.log (3 / 2)

/-- The critical exponent is strictly greater than two. -/
theorem two_lt_criticalExponent : 2 < criticalExponent := by
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  unfold criticalExponent
  apply (lt_div_iff₀ hlog).2
  have h := Real.log_lt_log
    (show 0 < (3 / 2 : ℝ) * (3 / 2) by norm_num)
    (show (3 / 2 : ℝ) * (3 / 2) < 3 by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  linarith

end HlawkaSchatten.AboveExponent
