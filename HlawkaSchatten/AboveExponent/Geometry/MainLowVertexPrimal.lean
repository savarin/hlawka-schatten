/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.MainActualFeatures
public import HlawkaSchatten.AboveExponent.Checks.MainLowDIdentity
public import HlawkaSchatten.AboveExponent.Geometry.MainLowActualTScore
public import HlawkaSchatten.AboveExponent.Geometry.MainLowActualInterpolation

/-!
# Original LOW vertex score on the same actual coordinates

Each vertex dual is eliminated on the actual angular budgets before the
common primal scores are mixed. Raw duals are never interpolated.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow

noncomputable def SharpTriple.lowVertexPrimal {p : ℝ} (Y : SharpTriple p)
    (P : LowParameters) : ℝ :=
  mainFeatureValue (fun j i => (P.C j i : ℝ)) Y.mainFeatures
    (fun j => (P.e j : ℝ)) Y.mainBonusFeatures

/-- The common vertex primal is exactly both full D columns and the original actual T column. -/
theorem SharpTriple.low_vertex_primal_columns {p : ℝ} (Y : SharpTriple p) (P : LowParameters) :
    Y.lowVertexPrimal P =
      mainDPrimal P p 0 ![Y.columnTotalRatio 0 0, Y.columnAbsRatio 0 0 0,
        Y.columnAbsRatio 0 0 1, Y.columnAbsRatio 0 0 2] +
      mainDPrimal P p 1 ![Y.columnTotalRatio 1 1, Y.columnAbsRatio 1 1 0,
        Y.columnAbsRatio 1 1 1, Y.columnAbsRatio 1 1 2] +
      Y.tColumnActualScore 2 2 (fun j => (P.C j.castSucc 2 : ℝ))
        (fun j => (P.e j.castSucc : ℝ)) (P.C 3 2 : ℝ) := by
  unfold SharpTriple.lowVertexPrimal mainFeatureValue
  rw [Fintype.sum_prod_type]
  simp [SharpTriple.mainFeatures, SharpTriple.mainBonusFeatures, mainDPrimal,
    SharpTriple.tColumnActualScore, SharpTriple.tColumnThreeRatios,
    projectionNext, projectionPrev, Fin.sum_univ_three, Fin.sum_univ_four]
  <;> ring

/-- The two actual D corrections and original T projection pay the complete vertex primal. -/
theorem SharpTriple.low_vertex_primal_le_endpoint_functionals {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (hP : P.Admissible)
    (htag : P.ProjectionContains (Y.columnAbsRatio 2 2 2 ^ (p - 1))) :
    Y.lowVertexPrimal P ≤
      max
        (P.functional (1 / (p - 1)) 0 (Y.lowActualArguments P 0))
        (P.functional (1 / (p - 1)) 1 (Y.lowActualArguments P 1)) +
      (lowTrialLine (1 / (p - 1)) - sharpReciprocal p) *
        (inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) - 1) := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have h0 := Y.low_d_functional_actual_identity hp P 0 (P.weights 0 : ℝ) (hw 0) hD0
  have h1 := Y.low_d_functional_actual_identity hp P 1 (P.weights 1 : ℝ) (hw 1) hD1
  have hTupper := Y.low_t_score_le_canonical_endpoints hp hp3 (hw 2) hT hhead P hP htag
  have hcaps := P.real_d_multiplier_caps hP hs
  have hpaid := Y.low_two_d_parameter_excess_bound hp hp3 (hw 0) (hw 1) hD0 hD1
    (sharpReciprocal_le_lowTrialLine hp hp3) hcaps.1 hcaps.2
  have hmax :
      max
        (P.functional (1 / (p - 1)) 0 (Y.lowActualArguments P 0))
        (P.functional (1 / (p - 1)) 1 (Y.lowActualArguments P 1)) =
      P.dFunctional (1 / (p - 1)) 0 (P.weights 0 : ℝ)
        (fourNatArguments (Y.mainDAngularArguments 0)) +
      P.dFunctional (1 / (p - 1)) 1 (P.weights 1 : ℝ)
        (fourNatArguments (Y.mainDAngularArguments 1)) +
      max
        (P.tFunctional (1 / (p - 1)) (P.endpoints 0)
          (threeNatArguments (Y.mainTAngularArguments (P.endpoints 0 : ℝ))))
        (P.tFunctional (1 / (p - 1)) (P.endpoints 1)
          (threeNatArguments (Y.mainTAngularArguments (P.endpoints 1 : ℝ)))) := by
    simp only [LowParameters.functional, SharpTriple.lowActualArguments]
    rw [max_add_add_left]
  rw [Y.low_vertex_primal_columns, hmax]
  linarith only [h0, h1, hTupper, hpaid]

/-- Both finite endpoint bounds give the full strict vertex bound with SAME actual input-sum payment. -/
theorem SharpTriple.low_vertex_primal_strict {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (R : Fin 2 → Checks.Support.Row)
    (hbind : ∀ k, P.check k.val (R k) = true) (hcheck : ∀ k, (R k).check = true)
    (htag : P.ProjectionContains (Y.columnAbsRatio 2 2 2 ^ (p - 1))) :
    Y.lowVertexPrimal P <
      (2 - lowTrialLine (1 / (p - 1))) * (∑ j : Fin 3, (P.point j : ℝ)) +
      lowTrialLine (1 / (p - 1)) + (∑ j : Fin 4, (P.e j : ℝ)) + (P.u : ℝ) +
      (lowTrialLine (1 / (p - 1)) - sharpReciprocal p) *
        (inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) - 1) := by
  have hP := (LowParameters.check_sound (hbind 0)).1
  have hu := Y.low_vertex_primal_le_endpoint_functionals hp hp3 hw hD0 hD1 hT hhead P hP htag
  have h0 := Y.low_actual_interpolated_support hp hp3 hw hD0 hD1 hT hhead P R hbind hcheck 0
  have h1 := Y.low_actual_interpolated_support hp hp3 hw hD0 hD1 hT hhead P R hbind hcheck 1
  exact hu.trans_lt (add_lt_add_of_lt_of_le (max_lt h0 h1) le_rfl)

end HlawkaSchatten.AboveExponent
