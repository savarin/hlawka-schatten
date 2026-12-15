module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Monotonicity of the actual p-times-Popoviciu baseline in Appendix Q, section 3. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem scale_one_sub_exp_monotone (c : ℝ) :
    MonotoneOn (fun p : ℝ => p * (1 - Real.exp (-c / p))) (Ioi 0) := by
  have hd (p : ℝ) (hp : 0 < p) :
      HasDerivAt (fun x : ℝ => x * (1 - Real.exp (-c / x)))
        (1 - Real.exp (-c / p) * (1 + c / p)) p := by
    have he0 : HasDerivAt (fun x : ℝ => -c / x) (c / p ^ 2) p := by
      convert! (hasDerivAt_const p (-c)).div (hasDerivAt_id p) hp.ne' using 1 <;>
        simp only [id_eq] <;> ring
    have he := (Real.hasDerivAt_exp (-c / p)).comp p he0
    have ht := (hasDerivAt_id p).mul ((hasDerivAt_const p 1).sub he)
    convert! ht using 1 <;> simp [Pi.div_apply, id_eq]
    all_goals field_simp [hp.ne'] <;> ring
  have hn (p : ℝ) : 0 ≤ 1 - Real.exp (-c / p) * (1 + c / p) := by
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c / p))
      (Real.exp_pos (-c / p)).le
    have he : Real.exp (-c / p) * Real.exp (c / p) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1 <;> ring
    rw [he] at ht
    nlinarith only [ht]
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0 : ℝ))
  · intro p hp
    exact (hd p hp).continuousAt.continuousWithinAt
  · intro p hp
    exact (hd p (interior_subset hp)).hasDerivWithinAt
  · intro p _hp
    exact hn p

theorem popoviciu_p_scale_mono {p0 p : ℝ} (hp0 : 0 < p0) (hp : p0 ≤ p) :
    2 * p0 * (1 - (2 : ℝ) ^ (-(1 / p0))) ≤
      2 * p * (1 - (2 : ℝ) ^ (-(1 / p))) := by
  have h := scale_one_sub_exp_monotone (Real.log 2) hp0 (hp0.trans_le hp) hp
  have he (t : ℝ) : (2 : ℝ) ^ (-(1 / t)) = Real.exp (-(Real.log 2) / t) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [he p0, he p]
  nlinarith only [h]

end HlawkaSchatten.AboveExponent.UpperRay
