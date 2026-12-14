/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.MainLowVertexPrimal
public import HlawkaSchatten.AboveExponent.Checks.MainLowPayloads
public import HlawkaSchatten.AboveExponent.Geometry.MainActualTarget
public import HlawkaSchatten.AboveExponent.Geometry.MainVertexWeights

/-!
# Original LOW exclusion from a complete literal payload

The only geometric input is an exact actual-own-size barycentric witness.
All finite row checks live in the payload. All angular correction and
common support are discharged on the same actual quartet.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow

/-- Each literal vertex uses the SAME common theta when interpreted as a real primal score. -/
theorem Checks.MainLow.LowCellPayload.vertex_coefficient_identity
    (cell : LowCellPayload) {p : ℝ} (Y : SharpTriple p) (v : Fin cell.vertexCount) :
    Y.lowVertexPrimal (cell.parameters v) =
      mainFeatureValue
        (mainSupportCoefficient (fun j => ((cell.parameters v).point j : ℝ))
          (fun j => (cell.theta j : ℝ)) ((cell.parameters v).u : ℝ))
        Y.mainFeatures (fun j => ((cell.parameters v).e j : ℝ)) Y.mainBonusFeatures := by
  simp only [SharpTriple.lowVertexPrimal, LowParameters.coefficient_cast, cell.sameTheta v]

/-- A complete original payload excludes the actual D/D/T triple on its exact guarded vertex hull. -/
theorem SharpTriple.not_low_cell_payload {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (cell : LowCellPayload) (w : Fin cell.vertexCount → ℝ)
    (hw0 : ∀ v, 0 ≤ w v) (hwsum : (∑ v, w v) = 1)
    (hn : ∀ j, lpNorm p (Y.inputs j) = ∑ v, w v * ((cell.parameters v).point j : ℝ))
    (htag : ∀ v, (cell.parameters v).ProjectionContains
      (Y.columnAbsRatio 2 2 2 ^ (p - 1))) : False := by
  let S : ℝ := inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  let L : ℝ := lowTrialLine (1 / (p - 1))
  let R : ℝ := (L - sharpReciprocal p) * (S - 1)
  let n (v : Fin cell.vertexCount) (j : Fin 3) : ℝ := ((cell.parameters v).point j : ℝ)
  let e (v : Fin cell.vertexCount) (j : Fin 4) : ℝ := ((cell.parameters v).e j : ℝ)
  let u (v : Fin cell.vertexCount) : ℝ := ((cell.parameters v).u : ℝ)
  let B (v : Fin cell.vertexCount) : ℝ := (∑ j, e v j) + u v
  let E (j : Fin 4) : ℝ := ∑ v, w v * e v j
  let U : ℝ := ∑ v, w v * u v
  have hP (v : Fin cell.vertexCount) : (cell.parameters v).Admissible :=
    (LowParameters.check_sound (cell.bindings v 0)).1
  have hE (j : Fin 4) : 0 ≤ E j :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (hw0 v)
      (((cell.parameters v).bonus_real_nonneg (hP v)).1 j))
  have hU : 0 ≤ U :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (hw0 v)
      ((cell.parameters v).bonus_real_nonneg (hP v)).2)
  have hstrict (v : Fin cell.vertexCount) : Y.lowVertexPrimal (cell.parameters v) <
      (2 - L) * (∑ j : Fin 3, n v j) + L + B v + R := by
    have h := Y.low_vertex_primal_strict hp hp3 hw hD0 hD1 hT hhead (cell.parameters v)
      (cell.rows v) (cell.bindings v) (cell.rowChecks v) (htag v)
    simpa only [L, n, B, e, u, R, S, add_assoc] using h
  have hs : S = ∑ v, w v * (∑ j : Fin 3, n v j) :=
    Y.original_vertex_size_identity w n hn
  have hbonus : (∑ v, w v * B v) = (∑ j : Fin 4, E j) + U := by
    simp only [B, E, U, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hreserve : (∑ v, w v * R) = R := by rw [← Finset.sum_mul, hwsum, one_mul]
  have htarget : (∑ v, w v * ((2 - L) * (∑ j : Fin 3, n v j) + L + B v + R)) =
      (2 - sharpReciprocal p) * S + sharpReciprocal p + (∑ j : Fin 4, E j) + U := by
    simp only [mul_add, Finset.sum_add_distrib]
    have hm := original_vertex_target_mix w (fun v => ∑ j : Fin 3, n v j) B L hwsum
    simp only [mul_add, Finset.sum_add_distrib] at hm
    rw [← hs, hbonus] at hm
    rw [hreserve, hbonus]
    dsimp only [R]
    linarith only [hm]
  have hmix : Y.mainTActualScore (fun j => (cell.theta j : ℝ)) E U =
      ∑ v, w v * Y.lowVertexPrimal (cell.parameters v) := by
    rw [Y.main_actual_vertex_identity w n u e (fun j => (cell.theta j : ℝ)) hwsum hn]
    apply Finset.sum_congr rfl
    intro v _
    rw [cell.vertex_coefficient_identity Y v]
  have hupper := original_finite_strict_weighted_bounds w
    (fun v => Y.lowVertexPrimal (cell.parameters v))
    (fun v => (2 - L) * (∑ j : Fin 3, n v j) + L + B v + R) hw0 hwsum hstrict
  rw [← hmix, htarget] at hupper
  have hlabel (m : Fin 3) : Y.HasColumnLabel m m := by
    fin_cases m
    · exact Or.inl hD0
    · exact Or.inl hD1
    · exact Or.inr hT
  have hheads (m : Fin 3) (ht : Y.IsTColumn m m) :
      stationarityTotal Y.inputs m < Y.pairUnit m m := by
    fin_cases m
    · have hd := hD0.1
      have ht0 := ht.1 0
      change 0 < Y.inputs 0 0 at ht0
      linarith only [hd, ht0]
    · have hd := hD1.1
      have ht1 := ht.1 1
      change 0 < Y.inputs 1 1 at ht1
      linarith only [hd, ht1]
    · exact hhead
  have hlower := Y.main_t_support_ge_actual_target hp (fun j => (cell.theta j : ℝ)) E U
    hE hU hw hlabel hheads hD0 hD1 hT
  exact (not_lt_of_ge hlower) hupper

end HlawkaSchatten.AboveExponent
