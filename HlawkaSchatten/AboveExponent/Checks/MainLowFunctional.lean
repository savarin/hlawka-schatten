/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowScalarFunctional
public import HlawkaSchatten.AboveExponent.Checks.MainLowArgumentDomains

/-!
# Original LOW full supported functional

Both literal knots are represented on exactly the same angular arguments.
Every original child, affine offset and the empty H=1 alternative is retained.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow

noncomputable def LowParameters.dFunctional (P : LowParameters)
    (t : ℝ) (i : Fin 3) (d : ℝ) (y : ℕ → ℝ) : ℝ :=
  2 * t * d + ∑ j : Fin 4, P.scalarFunctional t i d j (y j.val)

noncomputable def LowParameters.tFunctional (P : LowParameters)
    (t : ℝ) (rho : ℚ) (y : ℕ → ℝ) : ℝ :=
  if rho = 1 then
    (∑ j : Fin 4, (P.C j 2 : ℝ)) - 2 * (P.C 3 2 : ℝ) +
      (P.e 0 : ℝ) + (P.e 1 : ℝ) + (P.e 2 : ℝ)
  else
    let d : ℝ := (if rho = 0 then P.weights 2 else P.weights 3 : ℚ)
    let lower : ℝ := if rho = 0 then 0 else (1 - (11 / 5 : ℝ) * (t - 1 / 2)) / 3
    (2 * t + ((10253 / 20000 : ℝ) * t + 57 / 200) * (rho : ℝ)) * d -
      (P.C 3 2 : ℝ) * lower +
      ∑ j : Fin 3, P.scalarFunctional t 2 d j.castSucc (y j.val)

noncomputable def LowParameters.functional (P : LowParameters)
    (t : ℝ) (b : Fin 2) (y : ℕ → ℕ → ℝ) : ℝ :=
  P.dFunctional t 0 (P.weights 0 : ℝ) (y 0) +
    P.dFunctional t 1 (P.weights 1 : ℝ) (y 1) +
    P.tFunctional t (P.endpoints b) (y 2)

/-- All four original D children and their exact offset retain their full value. -/
theorem LowParameters.dBranch_knot_value (P : LowParameters) (knot : ℕ)
    (i : Fin 3) (d : ℚ) (y : ℕ → ℝ) :
    (P.dBranch knot i d).value y = P.dFunctional (lowKnotT knot) i (d : ℝ) y := by
  by_cases hk : knot = 0
  all_goals
    norm_num [LowParameters.dBranch, BranchSignature.value, LowParameters.dFunctional,
      LowParameters.scalar_knot_value, LowParameters.scalar, RequestSignature.value,
      HlawkaSchatten.AboveExponent.Checks.Support.cappedValue, LowParameters.scalarFunctional,
      lowPenaltyAlpha, lowPenaltyBeta, knotK, knotR, knotL, Fin.sum_univ_succ, Finset.sum_range_succ, lowKnotT, knotS, hk]
    <;> ring <;> simp

/-- Both original T alternatives retain every requested scalar and the exact H=1 constant. -/
theorem LowParameters.tBranch_knot_value (P : LowParameters) (knot : ℕ)
    (b : Fin 2) (y : ℕ → ℝ) :
    (P.tBranch knot (P.endpoints b)).value y =
      P.tFunctional (lowKnotT knot) (P.endpoints b) y := by
  by_cases hk : knot = 0 <;> fin_cases b <;> cases hkind : P.kind
  all_goals
    norm_num [LowParameters.tBranch, BranchSignature.value, LowParameters.tFunctional,
      LowParameters.endpoints, hkind, LowParameters.scalar_knot_value, LowParameters.scalar,
      RequestSignature.value, HlawkaSchatten.AboveExponent.Checks.Support.cappedValue,
      LowParameters.scalarFunctional, lowPenaltyAlpha, lowPenaltyBeta, knotK, knotR,
      Fin.sum_univ_succ, Finset.sum_range_succ, lowKnotT, knotS, knotL, hk]
    <;> ring <;> simp

/-- The original literal row is exactly the common full functional at either closed knot. -/
theorem LowParameters.functional_knot_value (P : LowParameters) (knot : ℕ)
    (b : Fin 2) (y : ℕ → ℕ → ℝ) :
    (P.expectedSignature knot).value (lowChoose b) y = P.functional (lowKnotT knot) b y := by
  fin_cases b
  all_goals
    norm_num [LowParameters.expectedSignature, RowSignature.value, lowChoose,
      LowParameters.functional, LowParameters.dBranch_knot_value,
      LowParameters.tBranch_knot_value, Finset.sum_range_succ]

end HlawkaSchatten.AboveExponent.Checks.MainLow
