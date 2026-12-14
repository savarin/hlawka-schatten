/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.MainPeakHeadMass
/-! # Every actual unitpair off-diagonal row has norm strictly below .68 -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Actual off-diagonal p-mass is strictly below .68^p; no actual pair-length bound is asserted. -/
theorem SharpTriple.peak_off_diagonal_power_lt {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (i : Fin 3) :
    |Y.pairUnit i (projectionNext i)|^p+|Y.pairUnit i (projectionPrev i)|^p < (17/25:ℝ)^p := by
  have hp0 : 0<p := by linarith only [two_lt_criticalExponent,hp]
  have hd := (Y.d_column_dominance hp i i (hw i) (hD i)).1
  have hhead := Y.peak_head_mass hp hp4 hw hD i
  have hs := Y.pair_unit_power_sum hp0 i
  have hs' : |Y.pairUnit i i|^p+|Y.pairUnit i (projectionNext i)|^p+
      |Y.pairUnit i (projectionPrev i)|^p=1 := by
    fin_cases i <;> simp [Fin.sum_univ_three,projectionNext,projectionPrev] at hs ⊢ <;>
      linarith only [hs]
  rw [abs_of_pos hd] at hs'
  linarith only [hhead,hs']

/-- The two actual off-diagonal coordinates of EVERY unitpair row have norm strictly below .68. -/
theorem SharpTriple.pair_off_diagonal_norm_lt_cap68 {p : ℝ}
    (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (i : Fin 3) :
    lpNorm p (![Y.pairUnit i (projectionNext i),Y.pairUnit i (projectionPrev i)]:Fin 2 → ℝ)<17/25 := by
  have hp0 : 0<p := by linarith only [two_lt_criticalExponent,hp]
  have hm := Y.peak_off_diagonal_power_lt hp hp4 hw hD i
  apply (Real.rpow_lt_rpow_iff (lpNorm_nonneg p _) (by norm_num : (0:ℝ)≤17/25) hp0).mp
  rw [lpNorm_rpow hp0]
  simpa only [Fin.sum_univ_two,Real.norm_eq_abs,Matrix.cons_val_zero,Matrix.cons_val_one] using hm

/-- The equivalent masked Fin3 vector has the SAME strict cap; it introduces no ordering of actual lengths. -/
theorem SharpTriple.pair_masked_off_diagonal_norm_lt_cap68 {p : ℝ}
    (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (i : Fin 3) : lpNorm p (fun m => if m=i then 0 else Y.pairUnit i m)<17/25 := by
  have hp0 : 0<p := by linarith only [two_lt_criticalExponent,hp]
  have hm := Y.peak_off_diagonal_power_lt hp hp4 hw hD i
  apply (Real.rpow_lt_rpow_iff (lpNorm_nonneg p _) (by norm_num : (0:ℝ)≤17/25) hp0).mp
  rw [lpNorm_rpow hp0]
  fin_cases i <;> simpa [Fin.sum_univ_three,Real.norm_eq_abs,Real.zero_rpow hp0.ne',
    projectionNext,projectionPrev,add_comm,add_left_comm,add_assoc] using hm

end HlawkaSchatten.AboveExponent
