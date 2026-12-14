/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ActualTProjection
public import HlawkaSchatten.AboveExponent.Calculus.TProjectionEndpoints

/-!
# Actual original T endpoint transport

The actual score is reconstructed exactly before taking its endpoint
maximum. All three entries and the diagonal use one original column.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def SharpTriple.tColumnThreeRatios {p : ℝ} (Y : SharpTriple p)
    (i m : Fin 3) : Fin 3 → ℝ :=
  ![Y.columnTotalRatio i m, Y.columnAbsRatio i m (projectionNext i),
    Y.columnAbsRatio i m (projectionPrev i)]

noncomputable def SharpTriple.tColumnThreeProjected {p : ℝ} (Y : SharpTriple p)
    (i m : Fin 3) (j : Fin 3) : ℝ :=
  tProjectedPower (Y.columnAbsRatio i m i ^ (p - 1)) (Y.tColumnThreeRatios i m j ^ (p - 1))

noncomputable def SharpTriple.tColumnActualScore {p : ℝ} (Y : SharpTriple p)
    (i m : Fin 3) (C e : Fin 3 → ℝ) (diag : ℝ) : ℝ :=
  (∑ j, (C j * Y.tColumnThreeRatios i m j + e j * min 1 (Y.tColumnThreeRatios i m j ^ p))) -
    diag * Y.columnAbsRatio i m i

private theorem three_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) (j : Fin 3) :
    Y.tColumnThreeRatios i m j ∈ Set.Icc (0 : ℝ) 1 := by
  have hd := Y.column_head_domains hp i m true hw hT (fun _ => hhead)
  fin_cases j
  · change Y.columnTotalRatio i m ∈ Set.Icc (0 : ℝ) 1
    exact ⟨hd.2.1, (hd.2.2.2 rfl).1⟩
  · change Y.columnAbsRatio i m (projectionNext i) ∈ Set.Icc (0 : ℝ) 1
    exact hd.2.2.1 _
  · change Y.columnAbsRatio i m (projectionPrev i) ∈ Set.Icc (0 : ℝ) 1
    exact hd.2.2.1 _

private theorem projected_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) (j : Fin 3) :
    Y.tColumnThreeProjected i m j ∈ Set.Icc (0 : ℝ) 1 := by
  have hd := Y.t_column_projected_domains hp i m hT hw hhead
  fin_cases j
  · change Y.tProjectedTotal i m ∈ Set.Icc (0 : ℝ) 1
    exact hd.1
  · change Y.tProjectedInput i m (projectionNext i) ∈ Set.Icc (0 : ℝ) 1
    exact hd.2 _
  · change Y.tProjectedInput i m (projectionPrev i) ∈ Set.Icc (0 : ℝ) 1
    exact hd.2 _

/-- The original SAME-column actual score equals its projected score at the actual diagonal. -/
theorem SharpTriple.t_column_actual_score_eq {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) (C e : Fin 3 → ℝ) (diag : ℝ) :
    Y.tColumnActualScore i m C e diag =
      tProjectionScore (p - 1) p (Y.tColumnThreeProjected i m) C e diag
        (Y.columnAbsRatio i m i) := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hr := Y.t_column_projection_diagonal hp i m hT hw hhead
  have hcurve (j : Fin 3) :
      tProjectionCurve (p - 1) (Y.tColumnThreeProjected i m j) (Y.columnAbsRatio i m i) =
        Y.tColumnThreeRatios i m j :=
    tProjectionCurve_reconstruct hs (three_domains hp Y i m hT hw hhead j).1 hr.2
  simp only [SharpTriple.tColumnActualScore, tProjectionScore, hcurve]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hd := three_domains hp Y i m hT hw hhead j
  have hpow : Y.tColumnThreeRatios i m j ^ p ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hd.1 hd.2 hp0.le
  rw [min_eq_right hpow]

/-- Original endpoint maxima bound the SAME actual T score, with no projected unit-row premise. -/
theorem SharpTriple.t_column_score_le_endpoints {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m)
    (hw : 0 < stationarityTotal Y.inputs m)
    (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m)
    (C e : Fin 3 → ℝ) (diag : ℝ) (hC : ∀ j, 0 ≤ C j) (he : ∀ j, 0 ≤ e j)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hinterval : Y.columnAbsRatio i m i ∈ Set.Icc lo hi) :
    Y.tColumnActualScore i m C e diag ≤
      max (tProjectionScore (p - 1) p (Y.tColumnThreeProjected i m) C e diag lo)
        (tProjectionScore (p - 1) p (Y.tColumnThreeProjected i m) C e diag hi) := by
  have hs : 1 ≤ p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hp1 : 1 ≤ p := by linarith only [two_lt_criticalExponent, hp]
  rw [Y.t_column_actual_score_eq hp i m hT hw hhead C e diag]
  exact tProjectionScore_le_endpoints hs hp1 (projected_domains hp Y i m hT hw hhead)
    hC he hlo hhi hinterval

end HlawkaSchatten.AboveExponent
