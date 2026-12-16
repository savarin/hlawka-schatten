/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic

/-! The positive bracket test itself pays the norm upper-bound guard used in its transport. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem scalarPhi_plus_norm_upper {r Rh Tu Wplus deltaLo : ℝ}
    (hr : r ≤ 33 / 250) (hRh0 : 0 ≤ Rh) (hRh1 : Rh ≤ 1)
    (hTu : 0 ≤ Tu) (hDelta : deltaLo < 1)
    (hPaid : 0 < (1 - Wplus) * (1 - Rh) +
      (1 + Tu) * (deltaLo - 1 - (1 - (53 / 50 : ℝ) * r) * Rh)) : Wplus < 1 := by
  have hc : 0 ≤ 1 - (53 / 50 : ℝ) * r := by linarith only [hr]
  have hOut : deltaLo - 1 - (1 - (53 / 50 : ℝ) * r) * Rh < 0 := by
    nlinarith only [mul_nonneg hc hRh0, hDelta]
  have hTerm := mul_neg_of_pos_of_neg (show 0 < 1 + Tu by linarith only [hTu]) hOut
  by_contra hn
  have hFirst : (1 - Wplus) * (1 - Rh) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [not_lt.mp hn]) (sub_nonneg.mpr hRh1)
  linarith only [hPaid, hFirst, hTerm]

end HlawkaSchatten.AboveExponent.Uniform
