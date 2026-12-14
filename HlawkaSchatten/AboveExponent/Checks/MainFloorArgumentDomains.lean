/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.MainFloorFunctional
public import HlawkaSchatten.AboveExponent.Checks.MainLowShape
public import Mathlib.Tactic.IntervalCases

/-! # Every original floor choice and requested scalar domain -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent.Checks.Support HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Exact signature choices and domains transfer to the original checked floor row. -/
theorem FloorParameters.checked_support_from_signature {P : FloorParameters} {k : Fin 5} {R : Row}
    (hbind : P.check k R=true) (hcheck : R.check=true) (choose : ℕ → ℕ)
    (hchoose : (P.expectedSignature k).ChoiceValid choose) (y : ℕ → ℕ → ℝ)
    (hy : (P.expectedSignature k).Domains choose y) :
    (P.expectedSignature k).value choose y<((P.expectedSignature k).target:ℝ) := by
  have heq := (FloorParameters.check_sound hbind).2
  have hc : (rowSignature R).ChoiceValid choose := by rwa [heq]
  have hd : (rowSignature R).Domains choose y := by rwa [heq]
  exact FloorParameters.checked_support hbind hcheck choose
    (rowSignature_choice_transfer R choose hc) y (rowSignature_domain_transfer R choose y hd)

/-- Every one of the three original floor columns has its sole recorded branch. -/
theorem FloorParameters.floor_choice_valid (P : FloorParameters) (k : Fin 5) :
    (P.expectedSignature k).ChoiceValid floorChoose := by
  intro i hi
  change i<3 at hi
  interval_cases i <;> norm_num [RowSignature.column,floorChoose,FloorParameters.expectedSignature]

/-- Every one of the twelve original requested domains is accounted for, with its knot-dependent cap. -/
theorem FloorParameters.floor_argument_domains (P : FloorParameters) (k : Fin 5)
    (y : ℕ → ℕ → ℝ)
    (hY : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ y i j ∧ y i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    (P.expectedSignature k).Domains floorChoose y := by
  intro i hi j hj
  have hi3 : i<3 := by change i<3 at hi;exact hi
  have hj4 : j<4 := by
    interval_cases i <;>
      simpa [RowSignature.branch,RowSignature.column,floorChoose,
        FloorParameters.expectedSignature,FloorParameters.branch] using hj
  have hh := hY i hi3 j hj4
  interval_cases i <;> interval_cases j <;>
    simpa [RowSignature.request,RowSignature.branch,RowSignature.column,floorChoose,
      FloorParameters.expectedSignature,FloorParameters.branch,FloorParameters.scalar] using hh

/-- A complete literal floor row strictly bounds its whole real functional on every original domain. -/
theorem FloorParameters.functional_checked_support {P : FloorParameters} {k : Fin 5} {R : Row}
    (hbind : P.check k R=true) (hcheck : R.check=true) (y : ℕ → ℕ → ℝ)
    (hY : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ y i j ∧ y i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    P.functional (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ) (P.fee k:ℝ) y<
      ((P.expectedSignature k).target:ℝ) := by
  have h := FloorParameters.checked_support_from_signature hbind hcheck floorChoose
    (P.floor_choice_valid k) y (P.floor_argument_domains k y hY)
  rwa [P.functional_knot_value] at h

end HlawkaSchatten.AboveExponent.Checks.MainFloor
