module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Integration of the logarithmic rate comparisons in Appendix Q.
Actual trial-rate estimates are separate analytic inputs. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem exponential_lower_of_derivative {p0 p c : ℝ} (f df : ℝ → ℝ)
    (hp : p0 ≤ p)
    (hf : ∀ x ∈ Ici p0, HasDerivAt f (df x) x)
    (hrate : ∀ x ∈ Ici p0, 0 ≤ df x + c * f x) :
    f p0 * Real.exp (-c * (p - p0)) ≤ f p := by
  let g : ℝ → ℝ := fun x => f x * Real.exp (c * (x - p0))
  have hdg (x : ℝ) (hx : x ∈ Ici p0) :
      HasDerivAt g ((df x + c * f x) * Real.exp (c * (x - p0))) x := by
    have he := (((hasDerivAt_id x).sub_const p0).const_mul c).exp
    convert! (hf x hx).fun_mul he using 1 <;>
      simp [g, Function.comp_def, id_eq]
    all_goals ring
  have hm : MonotoneOn g (Ici p0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici p0)
    · intro x hx
      exact (hdg x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hdg x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      exact mul_nonneg (hrate x (interior_subset hx)) (Real.exp_pos _).le
  have hh := hm (by exact le_refl p0) hp hp
  simp only [g, sub_self, mul_zero, Real.exp_zero, mul_one] at hh
  have hmul := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-c * (p - p0))).le
  have he : Real.exp (c * (p - p0)) * Real.exp (-c * (p - p0)) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  simpa only [mul_assoc, he, mul_one] using hmul

end HlawkaSchatten.AboveExponent.UpperRay
