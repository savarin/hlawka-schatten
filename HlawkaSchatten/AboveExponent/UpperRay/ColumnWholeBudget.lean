module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnBudgetFixed
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnBudgetMonotoneV2

/-! Original full closed-X global entry budgets, all max and lambda joins included. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem column565_high_budget {ell X : ℝ} (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hX : X ∈ Icc (1/2 : ℝ) (1 : ℝ)) :
    ell * X ^ (13 / 17 : ℝ) + (2 - ell) * (113/200 : ℝ) ^ (13 / 4 : ℝ) +
      entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ) < 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (27/50 : ℝ) X := by
  apply column_budget_endpoint_payments (by norm_num) hell0 hell (by norm_num) (by norm_num) hX
  · have h := original_column_budget_565_high_left
    norm_num at h ⊢
    exact h
  · have h := original_column_budget_565_high_right
    norm_num at h ⊢
    exact h

theorem column625_low_budget {ell X : ℝ} (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hX : X ∈ Icc (0 : ℝ) (7/10 : ℝ)) :
    ell * X ^ (13 / 17 : ℝ) + (2 - ell) * (5/8 : ℝ) ^ (13 / 4 : ℝ) +
      (56 / 125 : ℝ) ^ (13 / 4 : ℝ) < 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (56/125 : ℝ) X := by
  apply column_budget_endpoint_payments (by norm_num) hell0 hell (by norm_num) (by norm_num) hX
  · have h := original_column_budget_625_low_left
    norm_num at h ⊢
    exact h
  · have h := original_column_budget_625_low_right
    norm_num at h ⊢
    exact h

theorem column625_high_budget {ell X : ℝ} (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hX : X ∈ Icc (7/10 : ℝ) (1 : ℝ)) :
    ell * X ^ (13 / 17 : ℝ) + (2 - ell) * (5/8 : ℝ) ^ (13 / 4 : ℝ) +
      entryColumnBreak (7 / 10 : ℝ) ^ (13 / 4 : ℝ) < 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (56/125 : ℝ) X := by
  apply column_budget_endpoint_payments (by norm_num) hell0 hell (by norm_num) (by norm_num) hX
  · have h := original_column_budget_625_high_left
    norm_num at h ⊢
    exact h
  · have h := original_column_budget_625_high_right
    norm_num at h ⊢
    exact h

end HlawkaSchatten.AboveExponent.UpperRay
