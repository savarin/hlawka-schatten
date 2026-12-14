/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Calculus.Hessian
public import Mathlib.Tactic.FinCases

/-! # Hessian bounds on the affine chart with first coordinate one

The fixed first coordinate improves the residual lower bound by a full
power sum. Both off-axis coordinates may be signed or zero.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus

private theorem powerPair_sq_le_powerSum_mul_powerQuad {p : ℝ} (hp : 2 < p)
    (t w : Fin 2 → ℝ) :
    powerPair p t w ^ 2 ≤ powerSum p t * powerQuad p t w := by
  by_cases ht : t = 0
  · subst t
    simp [powerPair, powerSum, powerQuad, show p - 2 ≠ 0 by linarith,
      show p ≠ 0 by linarith]
  have hS := powerSum_pos (by linarith : 0 < p) ht
  have h := powerResidual_nonneg p t w (radialCoefficient p t w)
  rw [powerResidual_radial hp t w ht] at h
  have hm := mul_nonneg hS.le h
  have he : powerSum p t * (powerPair p t w ^ 2 / powerSum p t) =
      powerPair p t w ^ 2 := mul_div_cancel₀ _ hS.ne'
  nlinarith only [hm, he]

/-- The graph Hessian lies between the two exact powers of its power sum. -/
theorem normHessian_graph_bounds {p : ℝ} (hp : 2 < p) (t w : Fin 2 → ℝ) :
    (p - 1) * (1 + powerSum p t) ^ (1 / p - 2) * powerQuad p t w ≤
        normHessian p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] ∧
      normHessian p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] ≤
        (p - 1) * (1 + powerSum p t) ^ (1 / p - 1) * powerQuad p t w := by
  let S := 1 + powerSum p t
  let Q := powerQuad p t w
  let P := powerPair p t w
  have hS : 0 < S := by dsimp [S]; linarith [powerSum_nonneg p t]
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hcs : P ^ 2 ≤ (S - 1) * Q := by
    simpa [S, P, Q] using powerPair_sq_le_powerSum_mul_powerQuad hp t w
  have hv : (![1, t 0, t 1] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hs : powerSum p (![1, t 0, t 1] : Fin 3 → ℝ) = S := by
    simp [powerSum, S, Fin.sum_univ_three, Fin.sum_univ_two]
    <;> ring
  have hq : powerQuad p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] = Q := by
    simp [powerQuad, Q, Fin.sum_univ_three, Fin.sum_univ_two]
  have hpair : powerPair p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] = P := by
    simp [powerPair, P, Fin.sum_univ_three, Fin.sum_univ_two]
  have he : normHessian p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] =
      (p - 1) * S ^ (1 / p - 1) * (Q - P ^ 2 / S) := by
    rw [normHessian, powerResidual_radial hp _ _ hv, hs, hq, hpair]
  have hlo : Q / S ≤ Q - P ^ 2 / S := by
    apply (div_le_iff₀ hS).2
    have hcancel : (P ^ 2 / S) * S = P ^ 2 := div_mul_cancel₀ _ hS.ne'
    nlinarith only [hcs, hcancel]
  have hhi : Q - P ^ 2 / S ≤ Q := sub_le_self _ (div_nonneg (sq_nonneg _) hS.le)
  have hcoef : 0 ≤ (p - 1) * S ^ (1 / p - 1) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hS.le _)
  have hpow : S ^ (1 / p - 2) = S ^ (1 / p - 1) / S := by
    rw [show 1 / p - 2 = (1 / p - 1) - 1 by ring, Real.rpow_sub hS, Real.rpow_one]
  rw [he]
  constructor
  · have hh := mul_le_mul_of_nonneg_left hlo hcoef
    rw [hpow]
    convert! hh using 1 <;> ring
  · exact mul_le_mul_of_nonneg_left hhi hcoef

/-- The upper graph Hessian is bounded by the off-axis power quadratic. -/
theorem normHessian_graph_upper {p : ℝ} (hp : 2 < p) (t w : Fin 2 → ℝ) :
    normHessian p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] ≤
      (p - 1) * powerQuad p t w := by
  have h := (normHessian_graph_bounds hp t w).2
  have hpow : (1 + powerSum p t) ^ (1 / p - 1) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · linarith [powerSum_nonneg p t]
    · have hdiv : (1 : ℝ) / p < 1 := (div_lt_one (by linarith)).2 (by linarith)
      linarith
  have hQ : 0 ≤ powerQuad p t w := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ p - 1)) hQ
  exact h.trans (by simpa using hm)

/-- A norm bound on the graph gives the precise small-pair lower prefactor. -/
theorem normHessian_graph_lower {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (t w : Fin 2 → ℝ) (hS : 1 + powerSum p t ≤ b ^ (-p)) :
    b ^ (2 * p - 1) * ((p - 1) * powerQuad p t w) ≤
      normHessian p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] := by
  have hSpos : 0 < 1 + powerSum p t := by linarith [powerSum_nonneg p t]
  have hexp : 1 / p - 2 ≤ 0 := by
    have hdiv : (1 : ℝ) / p < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hpow := Real.rpow_le_rpow_of_nonpos hSpos hS hexp
  rw [← Real.rpow_mul hb.le] at hpow
  have he : -p * (1 / p - 2) = 2 * p - 1 := by field_simp; ring
  rw [he] at hpow
  have hQ : 0 ≤ powerQuad p t w := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hpow (mul_nonneg (by linarith : 0 ≤ p - 1) hQ)
  calc
    _ ≤ (p - 1) * (1 + powerSum p t) ^ (1 / p - 2) * powerQuad p t w := by
      convert! hh using 1 <;> ring
    _ ≤ _ := (normHessian_graph_bounds hp t w).1

end HlawkaSchatten.AboveExponent
