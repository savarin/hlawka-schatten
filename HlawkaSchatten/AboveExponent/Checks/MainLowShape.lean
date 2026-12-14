/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowValue

/-!
# Exact original low row shape and domain transport

The exact signature preserves every original length and selected field.
Valid choices and all requested domains transfer back to the paid row.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support

def RowSignature.column (S : RowSignature) (i : ℕ) : List BranchSignature := S.columns.getD i []
def RowSignature.branch (S : RowSignature) (i b : ℕ) : BranchSignature :=
  (S.column i).getD b (branchSignature default)
def RowSignature.request (S : RowSignature) (i b j : ℕ) : RequestSignature :=
  (S.branch i b).requests.getD j (requestSignature default)

def RowSignature.ChoiceValid (S : RowSignature) (choose : ℕ → ℕ) : Prop :=
  ∀ i, i < S.columns.length → choose i < (S.column i).length

def RowSignature.Domains (S : RowSignature) (choose : ℕ → ℕ) (y : ℕ → ℕ → ℝ) : Prop :=
  ∀ i, i < S.columns.length → ∀ j, j < (S.branch i (choose i)).requests.length →
    ((S.request i (choose i) j).lo : ℝ) ≤ y i j ∧ y i j ≤ ((S.request i (choose i) j).hi : ℝ)

/-- Every original column, including its entire ordered branch list, is preserved. -/
theorem rowSignature_column_eq (R : Row) (i : ℕ) :
    (rowSignature R).column i = (R.column i).branches.map branchSignature := by
  change (R.columns.map (fun c => c.branches.map branchSignature)).getD i
    ((default : Column).branches.map branchSignature) = _
  rw [List.getD_map]
  rfl

/-- Every selected original branch is preserved at the same index. -/
theorem rowSignature_branch_eq (R : Row) (i b : ℕ) :
    (rowSignature R).branch i b = branchSignature ((R.column i).branch b) := by
  unfold RowSignature.branch
  rw [rowSignature_column_eq, List.getD_map]
  rfl

/-- Every original requested field is preserved at the same index. -/
theorem rowSignature_request_eq (R : Row) (i b j : ℕ) :
    (rowSignature R).request i b j = requestSignature (((R.column i).branch b).request j) := by
  unfold RowSignature.request
  rw [rowSignature_branch_eq]
  change (((R.column i).branch b).requests.map requestSignature).getD j
    (requestSignature default) = _
  rw [List.getD_map]
  rfl

/-- The exact original column count is preserved. -/
theorem rowSignature_column_count (R : Row) : (rowSignature R).columns.length = R.columns.length := by
  simp only [rowSignature, List.length_map]

/-- The exact original branch count is preserved, including empty fallback columns. -/
theorem rowSignature_branch_count (R : Row) (i : ℕ) :
    ((rowSignature R).column i).length = (R.column i).branches.length := by
  rw [rowSignature_column_eq, List.length_map]

/-- The exact original request count is preserved, including the exact H=1 empty branch. -/
theorem rowSignature_request_count (R : Row) (i b : ℕ) :
    ((rowSignature R).branch i b).requests.length = ((R.column i).branch b).requests.length := by
  rw [rowSignature_branch_eq]
  simp only [branchSignature, List.length_map]

/-- Full signature choices are valid choices of the original paid row, never a fallback. -/
theorem rowSignature_choice_transfer (R : Row) (choose : ℕ → ℕ)
    (h : (rowSignature R).ChoiceValid choose) :
    ∀ i, i < R.columns.length → choose i < (R.column i).branches.length := by
  intro i hi
  have his : i < (rowSignature R).columns.length := by rwa [rowSignature_column_count]
  have hh := h i his
  rwa [rowSignature_branch_count] at hh

/-- Every requested signature interval is exactly the original requested interval. -/
theorem rowSignature_domain_transfer (R : Row) (choose : ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    (h : (rowSignature R).Domains choose y) :
    ∀ i, i < R.columns.length → ∀ j,
      j < ((R.column i).branch (choose i)).requests.length →
      ((((R.column i).branch (choose i)).request j).lo : ℝ) ≤ y i j ∧
        y i j ≤ ((((R.column i).branch (choose i)).request j).hi : ℝ) := by
  intro i hi j hj
  have his : i < (rowSignature R).columns.length := by rwa [rowSignature_column_count]
  have hjs : j < ((rowSignature R).branch i (choose i)).requests.length := by
    rwa [rowSignature_request_count]
  have hh := h i his j hjs
  rw [rowSignature_request_eq] at hh
  simpa only [requestSignature] using hh

/-- The full original checked row pays the formula using only formula-level choices and domains. -/
theorem LowParameters.checked_support_from_signature {P : LowParameters} {knot : ℕ} {R : Row}
    (hbind : P.check knot R = true) (hcheck : R.check = true) (choose : ℕ → ℕ)
    (hchoose : (P.expectedSignature knot).ChoiceValid choose) (y : ℕ → ℕ → ℝ)
    (hy : (P.expectedSignature knot).Domains choose y) :
    (P.expectedSignature knot).value choose y < ((P.expectedSignature knot).target : ℝ) := by
  have heq := (LowParameters.check_sound hbind).2.2
  have hc : (rowSignature R).ChoiceValid choose := by rwa [heq]
  have hd : (rowSignature R).Domains choose y := by rwa [heq]
  exact LowParameters.checked_support hbind hcheck choose
    (rowSignature_choice_transfer R choose hc) y (rowSignature_domain_transfer R choose y hd)

end HlawkaSchatten.AboveExponent.Checks.MainLow
