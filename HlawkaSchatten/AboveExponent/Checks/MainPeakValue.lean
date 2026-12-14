/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakContract
public import HlawkaSchatten.AboveExponent.Checks.MainLowValue
/-! # The complete original peak signature consumes every paid scalar bound -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeak
open Checks.MainLow Checks.Support

theorem PeakParameters.value_eq_expected {P : PeakParameters} {k : Fin 5} {R : Row}
    (h : P.check k R=true) (choose : ℕ → ℕ) (y : ℕ → ℕ → ℝ) :
    R.value choose y=(P.expectedSignature k).value choose y := by
  rw [← rowSignature_value R choose y,(PeakParameters.check_sound h).2]

/-- The exact complete checked row is consumed, including every branch/request and its original domain. -/
theorem PeakParameters.checked_support {P : PeakParameters} {k : Fin 5} {R : Row}
    (hbind : P.check k R=true) (hcheck : R.check=true) (choose : ℕ → ℕ)
    (hchoose : ∀ i,i<R.columns.length → choose i<(R.column i).branches.length)
    (y : ℕ → ℕ → ℝ)
    (hy : ∀ i,i<R.columns.length → ∀ j,
      j<((R.column i).branch (choose i)).requests.length →
      ((((R.column i).branch (choose i)).request j).lo:ℝ) ≤ y i j ∧
      y i j ≤ ((((R.column i).branch (choose i)).request j).hi:ℝ)) :
    (P.expectedSignature k).value choose y<((P.expectedSignature k).target:ℝ) := by
  have h := Row.check_sound hcheck choose hchoose y hy
  rw [PeakParameters.value_eq_expected hbind choose y] at h
  have ht : R.target=(P.expectedSignature k).target :=
    congrArg RowSignature.target (PeakParameters.check_sound hbind).2
  rwa [ht] at h

end HlawkaSchatten.AboveExponent.Checks.MainPeak
