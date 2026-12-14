/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakContract
public import HlawkaSchatten.AboveExponent.Checks.MainFloorFunctional
public import HlawkaSchatten.AboveExponent.Calculus.PeakDiscountClosedDomain
/-! # Every original literal beta fence bounds the same real .68discount -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.MainLow Checks.MainFloor

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
/-- Every original dyadic-looking rational datum is checked by ordinary exact integer/rational comparisons. -/
theorem peak_knot_beta_upper (k : Fin 5) :
    1-(17/25:ℝ)^((curveKnotS k:ℝ)+1) ≤ (peakKnotBeta k:ℝ) := by
  have hb := peakKnotBeta_bounds k
  have hx0 : 0 ≤ 1-(peakKnotBeta k:ℝ) := by exact_mod_cast (sub_pos.mpr hb.2).le
  have hr : 0<(mainKnotR k:ℝ) := by exact_mod_cast (mainKnot_exponent_identity k).2
  have he : ((curveKnotS k:ℝ)+1)*(mainKnotR k:ℝ)=((mainKnotK k+mainKnotR k:ℕ):ℝ) := by
    fin_cases k <;> norm_num [curveKnotS,mainKnotR,mainKnotK]
  suffices h : 1-(peakKnotBeta k:ℝ) ≤ (17/25:ℝ)^((curveKnotS k:ℝ)+1) by linarith only [h]
  apply (Real.rpow_le_rpow_iff hx0 (Real.rpow_nonneg (by norm_num) _) hr).mp
  rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤17/25),he]
  simp only [Real.rpow_natCast]
  fin_cases k <;> norm_num [peakKnotBeta,mainKnotK,mainKnotR]

/-- The actual original beta at each reciprocal knot is paid by the SAME recorded rational upper fence. -/
theorem peak_real_discount_knot_le (k : Fin 5) :
    peakDiscountBeta peakDiscountC (floorKnotT k) ≤ (peakKnotBeta k:ℝ) := by
  rw [peak_discount_beta_eq_power,floorKnotT_reciprocal]
  simpa only [one_div,inv_inv,add_comm] using peak_knot_beta_upper k

end HlawkaSchatten.AboveExponent.Checks.MainPeak
