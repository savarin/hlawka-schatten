/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakValue
public import HlawkaSchatten.AboveExponent.Checks.MainPeakFunctional
public import HlawkaSchatten.AboveExponent.Checks.MainLowShape
public import Mathlib.Tactic.IntervalCases
/-! # Every original peak scalar choice and domain, with two caps and a last plain discount -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeak
open Checks.MainLow Checks.Support Checks.MainFloor

theorem PeakParameters.checked_support_from_signature {P : PeakParameters} {k : Fin 5} {R : Row}
    (hbind : P.check k R=true) (hcheck : R.check=true) (choose : ℕ → ℕ)
    (hchoose : (P.expectedSignature k).ChoiceValid choose) (y : ℕ → ℕ → ℝ)
    (hy : (P.expectedSignature k).Domains choose y) :
    (P.expectedSignature k).value choose y<((P.expectedSignature k).target:ℝ) := by
  have heq := (PeakParameters.check_sound hbind).2
  have hc : (rowSignature R).ChoiceValid choose := by rwa [heq]
  have hd : (rowSignature R).Domains choose y := by rwa [heq]
  exact PeakParameters.checked_support hbind hcheck choose
    (rowSignature_choice_transfer R choose hc) y (rowSignature_domain_transfer R choose y hd)

theorem PeakParameters.peak_choice_valid (P : PeakParameters) (k : Fin 5) :
    (P.expectedSignature k).ChoiceValid floorChoose := by
  intro i hi
  change i<3 at hi
  interval_cases i <;> norm_num [RowSignature.column,floorChoose,PeakParameters.expectedSignature]

theorem PeakParameters.peak_argument_domains (P : PeakParameters) (k : Fin 5)
    (y : ℕ → ℕ → ℝ)
    (hY : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ y i j ∧ y i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    (P.expectedSignature k).Domains floorChoose y := by
  intro i hi j hj
  have hi3 : i<3 := by change i<3 at hi;exact hi
  have hj4 : j<4 := by
    interval_cases i <;> simpa [RowSignature.branch,RowSignature.column,floorChoose,
      PeakParameters.expectedSignature,PeakParameters.branch] using hj
  have hh := hY i hi3 j hj4
  interval_cases i <;> interval_cases j <;>
    simpa [RowSignature.request,RowSignature.branch,RowSignature.column,floorChoose,
      PeakParameters.expectedSignature,PeakParameters.branch,PeakParameters.scalar] using hh

/-- Every complete original row strictly bounds the SAME full real capped/capped/plain functional. -/
theorem PeakParameters.functional_checked_support {P : PeakParameters} {k : Fin 5} {R : Row}
    (hbind : P.check k R=true) (hcheck : R.check=true) (y : ℕ → ℕ → ℝ)
    (hY : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ y i j ∧ y i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    P.functional (floorKnotT k) (curveKnotL k:ℝ) (peakKnotBeta k:ℝ) (P.fee k:ℝ) y<
      ((P.expectedSignature k).target:ℝ) := by
  have h := PeakParameters.checked_support_from_signature hbind hcheck floorChoose
    (P.peak_choice_valid k) y (P.peak_argument_domains k y hY)
  have hy0 (i : Fin 3) (j : Fin 4) : 0 ≤ y i.val j.val := (hY i.val i.isLt j.val j.isLt).1
  rwa [P.functional_knot_value k y hy0] at h

end HlawkaSchatten.AboveExponent.Checks.MainPeak
