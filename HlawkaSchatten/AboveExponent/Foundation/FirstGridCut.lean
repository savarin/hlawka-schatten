/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Foundation.CriticalExponent

/-! # The exact threshold is inside the first original exponent cell -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

theorem first_grid_cut_lt_criticalExponent : (541/200 : ℝ) < criticalExponent := by
  have hn : (3 : ℕ)^341 < 2^541 := by decide
  have hpow : (3 : ℝ)^341 < 2^541 := by exact_mod_cast hn
  have hlog := Real.log_lt_log (by positivity : 0 < (3 : ℝ)^341) hpow
  rw [Real.log_pow,Real.log_pow] at hlog
  have hpos : 0 < Real.log (3/2 : ℝ) := Real.log_pos (by norm_num)
  unfold criticalExponent
  apply (lt_div_iff₀ hpos).mpr
  rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog]

end HlawkaSchatten.AboveExponent
