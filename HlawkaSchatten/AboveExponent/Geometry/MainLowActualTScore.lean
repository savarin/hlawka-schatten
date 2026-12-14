/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowTPrimal
public import HlawkaSchatten.AboveExponent.Geometry.ActualTEndpointTransport

/-!
# Actual LOW T score and the original canonical endpoints

The original actual T score is bounded by its two canonical endpoints.
Only its original projection tag and actual angular budget are used.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow

/-- The original three projection tags retain their common closed boundary. -/
def Checks.MainLow.LowParameters.ProjectionContains (P : LowParameters) (r : ℝ) : Prop :=
  match P.kind with
  | .low => r ≤ 1 / 9
  | .high => 1 / 9 ≤ r
  | .whole => True

/-- Original power tags give exactly the original closed diagonal intervals. -/
theorem Checks.MainLow.LowParameters.projection_diagonal_interval (P : LowParameters)
    {s h : ℝ} (hs : 0 < s) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (htag : P.ProjectionContains (h ^ s)) :
    h ∈ Set.Icc ((P.endpoints 0 : ℝ) ^ (1 / s)) ((P.endpoints 1 : ℝ) ^ (1 / s)) := by
  have ht : 0 < 1 / s := one_div_pos.mpr hs
  have hh9 := t_projection_diagonal_split hs hh (by norm_num :
    (1 / 9 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  cases hk : P.kind
  · have hp : h ^ s ≤ (1 / 9 : ℝ) := by simpa [LowParameters.ProjectionContains, hk] using htag
    simpa [LowParameters.endpoints, hk, Real.zero_rpow ht.ne', Real.zero_rpow (inv_ne_zero hs.ne')] using hh9.1 hp
  · have hp : (1 / 9 : ℝ) ≤ h ^ s := by simpa [LowParameters.ProjectionContains, hk] using htag
    simpa [LowParameters.endpoints, hk] using hh9.2 hp
  · simpa [LowParameters.endpoints, hk, Real.zero_rpow ht.ne', Real.zero_rpow (inv_ne_zero hs.ne')] using hh

/-- The SAME actual T projection supplies its complete original endpoint angular budget. -/
theorem SharpTriple.low_t_endpoint_primal_le_functional {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : 0 < stationarityTotal Y.inputs 2) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (hP : P.Admissible) (b : Fin 2) :
    P.tEndpointPrimal (1 / (p - 1)) (P.endpoints b : ℝ) (Y.tColumnThreeProjected 2 2) ≤
      P.tFunctional (1 / (p - 1)) (P.endpoints b)
        (threeNatArguments (Y.mainTAngularArguments (P.endpoints b : ℝ))) := by
  have hd := Y.t_column_projected_domains hp 2 2 hT hw hhead
  have hG (j : Fin 3) : Y.tColumnThreeProjected 2 2 j ∈ Set.Icc (0 : ℝ) 1 := by
    fin_cases j
    · exact hd.1
    · exact hd.2 0
    · exact hd.2 1
  have hb := Y.t_column_projected_budget hp 2 2 hT hw hhead
  have hbudget : sharpReciprocal p * Y.tColumnThreeProjected 2 2 0 +
      (2 - sharpReciprocal p) *
        (Y.tColumnThreeProjected 2 2 1 + Y.tColumnThreeProjected 2 2 2) = 2 := by
    simpa [SharpTriple.tColumnThreeProjected, SharpTriple.tColumnThreeRatios,
      SharpTriple.tProjectedTotal, SharpTriple.tProjectedInput, projectionNext, projectionPrev] using hb
  exact P.tFunctional_ge_primal hP b (actual_low_t_mem hp hp3).1
    (by linarith only [(sharpReciprocal_pos_and_lt_one hp).2])
    (sharpReciprocal_le_lowTrialLine hp hp3) (Y.tColumnThreeProjected 2 2) hG hbudget

/-- The original actual T score is paid by the same two canonical endpoint functionals. -/
theorem SharpTriple.low_t_score_le_canonical_endpoints {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : 0 < stationarityTotal Y.inputs 2) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (hP : P.Admissible)
    (htag : P.ProjectionContains (Y.columnAbsRatio 2 2 2 ^ (p - 1))) :
    Y.tColumnActualScore 2 2 (fun j => (P.C j.castSucc 2 : ℝ))
      (fun j => (P.e j.castSucc : ℝ)) (P.C 3 2 : ℝ) ≤
      max
        (P.tFunctional (1 / (p - 1)) (P.endpoints 0)
          (threeNatArguments (Y.mainTAngularArguments (P.endpoints 0 : ℝ))))
        (P.tFunctional (1 / (p - 1)) (P.endpoints 1)
          (threeNatArguments (Y.mainTAngularArguments (P.endpoints 1 : ℝ)))) := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hd := Y.column_head_domains hp 2 2 true hw hT (fun _ => hhead)
  have hi := P.projection_diagonal_interval hs (hd.2.2.1 2) htag
  have hC (j : Fin 3) : 0 ≤ (P.C j.castSucc 2 : ℝ) := P.real_coefficients_nonneg hP _ _
  have he (j : Fin 3) : 0 ≤ (P.e j.castSucc : ℝ) := (P.bonus_real_nonneg hP).1 _
  have hscore := Y.t_column_score_le_endpoints hp 2 2 hT hw hhead
    (fun j => (P.C j.castSucc 2 : ℝ)) (fun j => (P.e j.castSucc : ℝ)) (P.C 3 2 : ℝ)
    hC he (Real.rpow_nonneg (P.endpoint_real_mem 0).1 _)
      (Real.rpow_nonneg (P.endpoint_real_mem 1).1 _) hi
  have hG (j : Fin 3) : Y.tColumnThreeProjected 2 2 j ∈ Set.Icc (0 : ℝ) 1 := by
    have h := Y.t_column_projected_domains hp 2 2 hT hw hhead
    fin_cases j
    · exact h.1
    · exact h.2 0
    · exact h.2 1
  have hep (b : Fin 2) :
      tProjectionScore (p - 1) p (Y.tColumnThreeProjected 2 2)
        (fun j => (P.C j.castSucc 2 : ℝ)) (fun j => (P.e j.castSucc : ℝ))
          (P.C 3 2 : ℝ) ((P.endpoints b : ℝ) ^ (1 / (p - 1))) ≤
      P.tFunctional (1 / (p - 1)) (P.endpoints b)
        (threeNatArguments (Y.mainTAngularArguments (P.endpoints b : ℝ))) := by
    have h := Y.low_t_endpoint_primal_le_functional hp hp3 hw hT hhead P hP b
    rw [P.tEndpointPrimal_eq_projection hs (P.endpoint_real_mem b)
      (Y.tColumnThreeProjected 2 2) hG] at h
    simpa only [sub_add_cancel] using h
  exact hscore.trans (max_le_max (hep 0) (hep 1))

end HlawkaSchatten.AboveExponent
