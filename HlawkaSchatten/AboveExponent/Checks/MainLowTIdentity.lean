/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowFunctional
public import HlawkaSchatten.AboveExponent.Calculus.LowActualExponent
public import HlawkaSchatten.AboveExponent.Calculus.TProjectionEndpointBudgets
public import HlawkaSchatten.AboveExponent.Calculus.TProjectionKnots
public import HlawkaSchatten.AboveExponent.Geometry.MainActualArguments

/-!
# Original LOW T endpoint penalty

Only the original angular budget is transported. Endpoint data are not
assigned unit-row budgets or a new stationarity hypothesis.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow

noncomputable def LowParameters.tEndpointPrimal (P : LowParameters)
    (t rho : ℝ) (G : Fin 3 → ℝ) : ℝ :=
  (∑ j : Fin 3, ((P.C j.castSucc 2 : ℝ) * tEndpointPower rho (G j) ^ t +
    (P.e j.castSucc : ℝ) * min 1 (tEndpointPower rho (G j) ^ (1 + t)))) -
      (P.C 3 2 : ℝ) * rho ^ t

/-- The literal endpoint diagonal lower bound is paid at every original closed endpoint. -/
theorem LowParameters.endpoint_diagonal_lower (P : LowParameters) (b : Fin 2)
    {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) :
    (if P.endpoints b = 0 then (0 : ℝ)
      else (1 - (11 / 5 : ℝ) * (t - 1 / 2)) / 3) ≤ (P.endpoints b : ℝ) ^ t := by
  have ht0 : 0 < t := by linarith only [ht]
  fin_cases b <;> cases h : P.kind
  all_goals
    norm_num [LowParameters.endpoints, h, Real.zero_rpow ht0.ne', Real.one_rpow]
  all_goals first | exact one_ninth_affine_diagonal_lower ht | linarith only [ht]

/-- At an original nonconstant endpoint the full functional has exactly its original angular excess. -/
theorem LowParameters.tFunctional_excess_identity (P : LowParameters) {t : ℝ}
    (ht : 0 < t) (rho : ℚ) (hrho : rho ≠ 1) (G : Fin 3 → ℝ) :
    P.tFunctional t rho (threeNatArguments (fun j => tEndpointPower (rho : ℝ) (G j))) =
      P.tEndpointPrimal t (rho : ℝ) G -
        ((if rho = 0 then P.weights 2 else P.weights 3 : ℚ) : ℝ) * t *
          (lowTrialLine t * tEndpointPower (rho : ℝ) (G 0) +
            (2 - lowTrialLine t) *
              (tEndpointPower (rho : ℝ) (G 1) + tEndpointPower (rho : ℝ) (G 2)) -
                (2 + (2 - lowTrialLine t) * (rho : ℝ))) +
      (P.C 3 2 : ℝ) * ((rho : ℝ) ^ t -
        (if rho = 0 then 0 else (1 - (11 / 5 : ℝ) * (t - 1 / 2)) / 3)) := by
  by_cases hz : rho = 0
  all_goals
    simp only [LowParameters.tFunctional, hrho, hz, ite_true, ite_false, LowParameters.tEndpointPrimal,
      LowParameters.scalarFunctional, Fin.sum_univ_three, threeNatArguments]
    norm_num [lowPenaltyAlpha, lowPenaltyBeta]
    unfold lowTrialLine
    field_simp [ht.ne']
    <;> ring <;> simp
  
/-- The original endpoint angular budget pays the entire T score without new row constraints. -/
theorem LowParameters.tFunctional_ge_primal (P : LowParameters) (hP : P.Admissible)
    (b : Fin 2) {t ell : ℝ} (ht : (1 / 2 : ℝ) ≤ t)
    (hell : ell < 2) (hprime : ell ≤ lowTrialLine t) (G : Fin 3 → ℝ)
    (hG : ∀ j, G j ∈ Set.Icc (0 : ℝ) 1)
    (hbudget : ell * G 0 + (2 - ell) * (G 1 + G 2) = 2) :
    P.tEndpointPrimal t (P.endpoints b : ℝ) G ≤
      P.tFunctional t (P.endpoints b)
        (threeNatArguments (fun j => tEndpointPower (P.endpoints b : ℝ) (G j))) := by
  have ht0 : 0 < t := by linarith only [ht]
  by_cases hr : P.endpoints b = 1
  · simp [LowParameters.tEndpointPrimal, LowParameters.tFunctional, hr,
      tEndpointPower, Fin.sum_univ_three, Fin.sum_univ_four]
    <;> ring <;> simp
  · have hw2 : (0 : ℝ) ≤ (P.weights 2 : ℝ) := by exact_mod_cast hP.2.1 2
    have hw3 : (0 : ℝ) ≤ (P.weights 3 : ℝ) := by exact_mod_cast hP.2.1 3
    have hD : 0 ≤ ((if P.endpoints b = 0 then P.weights 2 else P.weights 3 : ℚ) : ℝ) * t := by
      by_cases hz : P.endpoints b = 0
      · simp only [hz, ite_true]
        exact mul_nonneg hw2 ht0.le
      · simp only [hz, ite_false]
        exact mul_nonneg hw3 ht0.le
    have hn := tEndpointPower_primed_nonpos hell hprime hD
      (P.endpoint_real_mem b) (hG 0) hbudget
    have hd := mul_le_mul_of_nonneg_left (P.endpoint_diagonal_lower b ht)
      (P.real_coefficients_nonneg hP 3 2)
    rw [P.tFunctional_excess_identity ht0 (P.endpoints b) hr G]
    nlinarith only [hn, hd]

end HlawkaSchatten.AboveExponent.Checks.MainLow
