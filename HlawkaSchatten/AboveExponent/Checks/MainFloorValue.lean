/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
public import HlawkaSchatten.AboveExponent.Checks.MainLowValue

/-! # Exact value transport of the original five-knot floor rows -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent.Checks.Support HlawkaSchatten.AboveExponent.Checks.MainLow

/-- Original floor correspondence retains the SAME complete scalar row value. -/
theorem FloorParameters.value_eq_expected {P : FloorParameters} {k : Fin 5} {R : Row}
    (h : P.check k R=true) (choose : ℕ → ℕ) (y : ℕ → ℕ → ℝ) :
    R.value choose y=(P.expectedSignature k).value choose y := by
  rw [← rowSignature_value R choose y,(FloorParameters.check_sound h).2]

/-- The finite original row pays its physical signature only on every retained original scalar domain. -/
theorem FloorParameters.checked_support {P : FloorParameters} {k : Fin 5} {R : Row}
    (hbind : P.check k R=true) (hcheck : R.check=true) (choose : ℕ → ℕ)
    (hchoose : ∀ i,i<R.columns.length → choose i<(R.column i).branches.length)
    (y : ℕ → ℕ → ℝ)
    (hy : ∀ i,i<R.columns.length → ∀ j,
      j<((R.column i).branch (choose i)).requests.length →
      ((((R.column i).branch (choose i)).request j).lo:ℝ) ≤ y i j ∧
      y i j ≤ ((((R.column i).branch (choose i)).request j).hi:ℝ)) :
    (P.expectedSignature k).value choose y<((P.expectedSignature k).target:ℝ) := by
  have h := Row.check_sound hcheck choose hchoose y hy
  rw [FloorParameters.value_eq_expected hbind choose y] at h
  have ht : R.target=(P.expectedSignature k).target :=
    congrArg RowSignature.target (FloorParameters.check_sound hbind).2
  rwa [ht] at h

end HlawkaSchatten.AboveExponent.Checks.MainFloor
