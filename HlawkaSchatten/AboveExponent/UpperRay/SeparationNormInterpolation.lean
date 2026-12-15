/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.DiagonalConstruction.Basic
public import Mathlib.Analysis.MeanInequalities
/-! # Finite Holder interpolation in reciprocal exponent for original Q4 -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- The exact finite interpolation includes zero coordinates, the zero vector and both weight endpoints. -/
theorem separation_norm_interpolate {ι : Type*} [Fintype ι] (v : ι → ℝ)
    {p q r a b : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hrec : 1 / r = a / p + b / q) :
    lpNorm r v ≤ (lpNorm p v) ^ a * (lpNorm q v) ^ b := by
  classical
  let θ := a * r / p
  have hsum : θ + b * r / q = 1 := by
    calc
      _ = r * (a / p + b / q) := by dsimp only [θ]; ring
      _ = r * (1 / r) := by rw [← hrec]
      _ = 1 := by field_simp
  have ht0 : 0 ≤ θ := div_nonneg (mul_nonneg ha hr.le) hp.le
  have ht1 : θ ≤ 1 := by
    have hh := div_nonneg (mul_nonneg hb hr.le) hq.le
    linarith only [hsum, hh]
  have hβ : 1 - θ = b * r / q := by linarith only [hsum]
  have he : θ * p + (1 - θ) * q = r := by
    rw [hβ]
    calc
      _ = (a + b) * r := by dsimp only [θ]; field_simp <;> ring
      _ = r := by rw [hab, one_mul]
  have hSp : 0 ≤ ∑ i, ‖v i‖ ^ p :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) p)
  have hSq : 0 ≤ ∑ i, ‖v i‖ ^ q :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) q)
  have hSr : 0 ≤ ∑ i, ‖v i‖ ^ r :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) r)
  have hm := Real.lyapunov_inequality_of_nonneg
    (s := Finset.univ) (w := fun _ => (1 : ℝ)) (f := fun i => ‖v i‖)
    (by intro i hi; norm_num) (fun i _ => norm_nonneg (v i)) hp.le hq.le ht0 ht1
  simp only [one_mul, he] at hm
  have hroot := Real.rpow_le_rpow hSr hm (one_div_nonneg.mpr hr.le)
  have hpPow (x : ℝ) (hx : 0 ≤ x) :
      (x ^ θ) ^ (1 / r) = (x ^ (1 / p)) ^ a := by
    rw [← Real.rpow_mul hx, ← Real.rpow_mul hx]
    congr 1
    dsimp only [θ]
    field_simp
    <;> ring
  have hqPow (x : ℝ) (hx : 0 ≤ x) :
      (x ^ (1 - θ)) ^ (1 / r) = (x ^ (1 / q)) ^ b := by
    rw [← Real.rpow_mul hx, ← Real.rpow_mul hx, hβ]
    congr 1
    field_simp
    <;> ring
  rw [Real.mul_rpow (Real.rpow_nonneg hSp θ) (Real.rpow_nonneg hSq (1 - θ)),
    hpPow _ hSp, hqPow _ hSq] at hroot
  exact hroot

end HlawkaSchatten.AboveExponent.UpperRay
