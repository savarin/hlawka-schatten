module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The quadratic exponential bound used in the original cyclic rate calculation. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem exponential_factor_bounds {x : ℝ} (hx : 0 < x) :
    0 < Real.exp x - 1 ∧ x ≤ Real.exp x - 1 ∧
      x / (2 + x) ≤ 1 - x / (Real.exp x - 1) := by
  have hE : 0 < Real.exp x - 1 := by
    have h := Real.exp_lt_exp.mpr hx
    simpa only [Real.exp_zero, sub_pos] using h
  have hlin : x ≤ Real.exp x - 1 := by linarith only [Real.add_one_le_exp x]
  refine ⟨hE, hlin, ?_⟩
  have he : 1 - x / (Real.exp x - 1) =
      (Real.exp x - 1 - x) / (Real.exp x - 1) := by
    field_simp [hE.ne'] <;> ring
  rw [he]
  apply (div_le_div_iff₀ (by linarith : 0 < 2 + x) hE).mpr
  nlinarith only [Real.quadratic_le_exp_of_nonneg hx.le]

end HlawkaSchatten.AboveExponent.UpperRay
