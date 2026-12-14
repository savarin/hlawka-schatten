/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import Mathlib.Data.List.GetD

/-!
# Exact value transport for original low MAIN correspondence

Only the already verified scalar bound field is absent from signatures.
Every value, branch, child, offset, domain, exponent and mode is retained.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support

noncomputable def RequestSignature.value (R : RequestSignature) (y : ℝ) : ℝ :=
  match R.mode with
  | .plain => plainValue R.k R.r R.c R.d R.e y
  | .capped => cappedValue R.k R.r R.c R.d R.e y

noncomputable def BranchSignature.value (B : BranchSignature) (y : ℕ → ℝ) : ℝ :=
  (B.offset : ℝ) + ∑ j ∈ Finset.range B.requests.length,
    (B.requests.getD j (requestSignature default)).value (y j)

noncomputable def RowSignature.value (R : RowSignature)
    (choose : ℕ → ℕ) (y : ℕ → ℕ → ℝ) : ℝ :=
  (R.fee : ℝ) + ∑ i ∈ Finset.range R.columns.length,
    ((R.columns.getD i []).getD (choose i) (branchSignature default)).value (y i)

/-- The original scalar value depends on every signature field and not its paid upper bound. -/
theorem requestSignature_value (R : ScalarRequest) (y : ℝ) :
    (requestSignature R).value y = R.value y := by
  cases h : R.mode <;> simp only [requestSignature, RequestSignature.value, ScalarRequest.value, h]

/-- Exact original branch-value transport retains every request and its index. -/
theorem branchSignature_value (B : Branch) (y : ℕ → ℝ) :
    (branchSignature B).value y = B.value y := by
  simp only [branchSignature, BranchSignature.value, List.length_map, List.getD_map,
    requestSignature_value, Branch.value, Branch.request]

private theorem row_signature_column (R : Row) (i : ℕ) :
    (rowSignature R).columns.getD i [] = (R.column i).branches.map branchSignature := by
  change (R.columns.map (fun c => c.branches.map branchSignature)).getD i
    ((default : Column).branches.map branchSignature) = _
  rw [List.getD_map]
  rfl

/-- Exact row-value transport retains all columns, choices, children and list lengths. -/
theorem rowSignature_value (R : Row) (choose : ℕ → ℕ) (y : ℕ → ℕ → ℝ) :
    (rowSignature R).value choose y = R.value choose y := by
  unfold RowSignature.value Row.value
  have hfee : (rowSignature R).fee = R.fee := rfl
  have hlen : (rowSignature R).columns.length = R.columns.length := by
    simp only [rowSignature, List.length_map]
  rw [hfee, hlen]
  apply congrArg (fun z : ℝ => (R.fee : ℝ) + z)
  apply Finset.sum_congr rfl
  intro i _
  rw [row_signature_column, List.getD_map]
  exact branchSignature_value _ _

/-- A successful exact finite correspondence transports the SAME original row value. -/
theorem LowParameters.value_eq_expected {P : LowParameters} {knot : ℕ} {R : Row}
    (h : P.check knot R = true) (choose : ℕ → ℕ) (y : ℕ → ℕ → ℝ) :
    R.value choose y = (P.expectedSignature knot).value choose y := by
  rw [← rowSignature_value R choose y, (LowParameters.check_sound h).2.2]

/-- The original checked scalar row pays the exact physical-formula signature, with all domains explicit. -/
theorem LowParameters.checked_support {P : LowParameters} {knot : ℕ} {R : Row}
    (hbind : P.check knot R = true) (hcheck : R.check = true) (choose : ℕ → ℕ)
    (hchoose : ∀ i, i < R.columns.length → choose i < (R.column i).branches.length)
    (y : ℕ → ℕ → ℝ)
    (hy : ∀ i, i < R.columns.length → ∀ j,
      j < ((R.column i).branch (choose i)).requests.length →
      ((((R.column i).branch (choose i)).request j).lo : ℝ) ≤ y i j ∧
        y i j ≤ ((((R.column i).branch (choose i)).request j).hi : ℝ)) :
    (P.expectedSignature knot).value choose y < ((P.expectedSignature knot).target : ℝ) := by
  have h := Row.check_sound hcheck choose hchoose y hy
  rw [LowParameters.value_eq_expected hbind choose y] at h
  have ht : R.target = (P.expectedSignature knot).target :=
    congrArg RowSignature.target (LowParameters.check_sound hbind).2.2
  rwa [ht] at h

end HlawkaSchatten.AboveExponent.Checks.MainLow
