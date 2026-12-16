/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

/-! Quantitative Bernstein lower bounds for ordinary rational power-coefficient data. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.PolynomialBernstein
open scoped Polynomial BigOperators
open Polynomial

noncomputable def ofPowerCoeffs : List ℚ → ℚ[X]
  | [] => 0
  | c :: cs => C c + X * ofPowerCoeffs cs

noncomputable def evalPowerCoeffs (cs : List ℚ) (x : ℝ) : ℝ :=
  (ofPowerCoeffs cs).eval₂ (Rat.castHom ℝ) x

@[simp] theorem evalPowerCoeffs_nil (x : ℝ) : evalPowerCoeffs [] x = 0 := by
  simp [evalPowerCoeffs, ofPowerCoeffs]

@[simp] theorem evalPowerCoeffs_cons (c : ℚ) (cs : List ℚ) (x : ℝ) :
    evalPowerCoeffs (c :: cs) x = (c : ℝ) + x * evalPowerCoeffs cs x := by
  simp [evalPowerCoeffs, ofPowerCoeffs]

noncomputable def bernsteinPolynomial (n : ℕ) (b : Fin (n+1) → ℚ) : ℚ[X] :=
  ∑ i : Fin (n+1), C (b i) * _root_.bernsteinPolynomial ℚ n i

/-- The exact lower endpoint of the coefficient hull is valid on the entire closed interval.
The identity and every coefficient comparison are proof obligations of each actual instance. -/
theorem eval_lower_bound (cs : List ℚ) (n : ℕ) (b : Fin (n+1) → ℚ) (m : ℚ)
    (hid : ofPowerCoeffs cs = bernsteinPolynomial n b)
    (hb : ∀ i, m ≤ b i) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (m : ℝ) ≤ evalPowerCoeffs cs x := by
  let w : Fin (n+1) → ℝ := fun i => (_root_.bernsteinPolynomial ℝ n i).eval x
  have hw (i : Fin (n+1)) : 0 ≤ w i := by
    have hx0 := hx.1
    have hx1 : 0 ≤ 1-x := sub_nonneg.mpr hx.2
    dsimp [w, _root_.bernsteinPolynomial]
    simp only [eval_mul, eval_pow, eval_natCast, eval_X, eval_sub, eval_one]
    positivity
  have hsum : (∑ i : Fin (n+1), w i) = 1 := by
    have h := congrArg (fun q : ℝ[X] => q.eval x) (_root_.bernsteinPolynomial.sum ℝ n)
    simpa [w, Finset.sum_range, eval_finsetSum] using h
  have heval : evalPowerCoeffs cs x = ∑ i : Fin (n+1), (b i : ℝ) * w i := by
    rw [evalPowerCoeffs, hid]
    simp [bernsteinPolynomial, w, _root_.bernsteinPolynomial, eval₂_finsetSum,
      eval₂_pow, eval₂_sub, eval₂_one, eval₂_X]
  calc
    (m : ℝ) = ∑ i : Fin (n+1), (m : ℝ) * w i := by
      rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ i : Fin (n+1), (b i : ℝ) * w i := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb i) (hw i)
    _ = evalPowerCoeffs cs x := heval.symm

end HlawkaSchatten.AboveExponent.Uniform.PolynomialBernstein
