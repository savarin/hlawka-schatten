/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.MainFloorActualRows
public import HlawkaSchatten.AboveExponent.Geometry.DDDComparableWeights
public import HlawkaSchatten.AboveExponent.Checks.MainPeakBonusPayment
/-! # Actual unchanged rows supply every original peak angular and bonus premise -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The original beta at the actual reciprocal parameter equals exactly 1-.68^p. -/
theorem peak_discount_actual_beta_eq (p : ℝ) :
    peakDiscountBeta peakDiscountC (1/(p-1))=1-(17/25:ℝ)^p := by
  rw [peak_discount_beta_eq_power]
  simp only [one_div,inv_inv]
  congr 2
  ring

/-- Every actual column, not merely their sum, has its original angular budget two. -/
theorem SharpTriple.peak_rows_column_budget {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (i : Fin 3) :
    sharpReciprocal p*Y.floorPowerRows i 0+(2-sharpReciprocal p)*
      (Y.floorPowerRows i 1+Y.floorPowerRows i 2+Y.floorPowerRows i 3)=2 := by
  have h := Y.d_column_angular_budget hp i i (hw i) (hD i)
  change sharpReciprocal p*Y.columnTotalRatio i i^(p-1)+(2-sharpReciprocal p)*
    (Y.columnAbsRatio i i 0^(p-1)+Y.columnAbsRatio i i 1^(p-1)+Y.columnAbsRatio i i 2^(p-1))=2
  dsimp only [SharpTriple.columnTotalRatio,SharpTriple.columnAbsRatio]
  simpa only [Fin.sum_univ_three] using h

/-- The original constant angular charge is a consequence of the same actual (P), without a cap premise. -/
theorem SharpTriple.peak_rows_constant_angular_nonneg {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i) :
    0 ≤ ∑ i,(1-Y.floorPowerRows i 0) := by
  have h := Y.ddd_comparable_angular_nonneg_of_pairwise hp hw hD (fun _ => 1)
    (by intro i;norm_num) (by intro i j;norm_num)
  simpa only [one_mul,SharpTriple.floorPowerRows] using h

/-- A negated actual head-mass cap supplies ALL4 original discounted row tests on the SAME unit heads. -/
theorem SharpTriple.peak_rows_discounted_unit_bonus {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (hbeta : Y.pairUnit 2 2^p ≤ peakDiscountBeta peakDiscountC (1/(p-1))) (h : Fin 4) :
    1 ≤ peakBonusValue (fun i => Y.floorPowerRows i h) (1/(p-1))
      (peakDiscountBeta peakDiscountC (1/(p-1))) := by
  have hs : p-1 ≠ 0 := by linarith only [two_lt_criticalExponent,hp]
  have hq : 1+1/(p-1)=p/(p-1) := by field_simp [hs];ring
  dsimp only [peakBonusValue,SharpTriple.floorPowerRows]
  rw [hq]
  exact Y.ddd_discounted_row_bonus hp hw hD h hbeta

end HlawkaSchatten.AboveExponent
