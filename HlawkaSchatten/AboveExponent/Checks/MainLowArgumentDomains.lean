/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowShape
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# Original LOW choices and scalar argument domains

Every original D request and both original T alternatives are accounted
for. The exact H=1 alternative has no scalar children to discard.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow

/-- The two D columns have their only branch; T keeps the selected original endpoint. -/
def lowChoose (b : Fin 2) (i : ℕ) : ℕ := if i = 2 then b.val else 0

/-- Both original T alternatives and both D branches are valid at every original low formula. -/
theorem LowParameters.low_choice_valid (P : LowParameters) (knot : ℕ) (b : Fin 2) :
    (P.expectedSignature knot).ChoiceValid (lowChoose b) := by
  intro i hi
  change i < 3 at hi
  interval_cases i
  · norm_num [RowSignature.column, lowChoose, LowParameters.expectedSignature]
  · norm_num [RowSignature.column, lowChoose, LowParameters.expectedSignature]
  · simpa [RowSignature.column, lowChoose, LowParameters.expectedSignature] using b.isLt

/-- Every original requested scalar is inside its literal D or projected T interval. -/
theorem LowParameters.low_argument_domains (P : LowParameters) (knot : ℕ) (b : Fin 2)
    (y : ℕ → ℕ → ℝ)
    (hD0 : ∀ j, j < 4 → 0 ≤ y 0 j ∧ y 0 j ≤ (if j = 0 then 2 else 1))
    (hD1 : ∀ j, j < 4 → 0 ≤ y 1 j ∧ y 1 j ≤ (if j = 0 then 2 else 1))
    (hT : ∀ j, j < 3 → (P.endpoints b : ℝ) ≤ y 2 j ∧ y 2 j ≤ 1) :
    (P.expectedSignature knot).Domains (lowChoose b) y := by
  intro i hi
  change i < 3 at hi
  interval_cases i
  · intro j hj
    have hj4 : j < 4 := by
      simpa [RowSignature.branch, RowSignature.column, lowChoose,
        LowParameters.expectedSignature, LowParameters.dBranch] using hj
    have hh := hD0 j hj4
    interval_cases j <;>
      simpa [RowSignature.request, RowSignature.branch, RowSignature.column, lowChoose,
        LowParameters.expectedSignature, LowParameters.dBranch, LowParameters.scalar] using hh
  · intro j hj
    have hj4 : j < 4 := by
      simpa [RowSignature.branch, RowSignature.column, lowChoose,
        LowParameters.expectedSignature, LowParameters.dBranch] using hj
    have hh := hD1 j hj4
    interval_cases j <;>
      simpa [RowSignature.request, RowSignature.branch, RowSignature.column, lowChoose,
        LowParameters.expectedSignature, LowParameters.dBranch, LowParameters.scalar] using hh
  · intro j hj
    fin_cases b <;> cases hkind : P.kind
    all_goals
      simp [RowSignature.branch, RowSignature.column, lowChoose, LowParameters.expectedSignature,
        LowParameters.tBranch, LowParameters.endpoints, hkind] at hj
    all_goals
      have hh := hT j hj
      interval_cases j <;>
        simpa [RowSignature.request, RowSignature.branch, RowSignature.column, lowChoose,
          LowParameters.expectedSignature, LowParameters.tBranch, LowParameters.scalar,
          LowParameters.endpoints, hkind] using hh

/-- The paid literal row supports the actual original-domain arguments at either endpoint. -/
theorem LowParameters.low_checked_support {P : LowParameters} {knot : ℕ}
    {R : HlawkaSchatten.AboveExponent.Checks.Support.Row}
    (hbind : P.check knot R = true) (hcheck : R.check = true) (b : Fin 2)
    (y : ℕ → ℕ → ℝ)
    (hD0 : ∀ j, j < 4 → 0 ≤ y 0 j ∧ y 0 j ≤ (if j = 0 then 2 else 1))
    (hD1 : ∀ j, j < 4 → 0 ≤ y 1 j ∧ y 1 j ≤ (if j = 0 then 2 else 1))
    (hT : ∀ j, j < 3 → (P.endpoints b : ℝ) ≤ y 2 j ∧ y 2 j ≤ 1) :
    (P.expectedSignature knot).value (lowChoose b) y < ((P.expectedSignature knot).target : ℝ) :=
  LowParameters.checked_support_from_signature hbind hcheck (lowChoose b)
    (P.low_choice_valid knot b) y (P.low_argument_domains knot b y hD0 hD1 hT)

end HlawkaSchatten.AboveExponent.Checks.MainLow
