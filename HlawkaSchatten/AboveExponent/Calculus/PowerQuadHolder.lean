/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.Hessian
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The original power-mean bound for the finite norm Hessian

Finite Holder uses exponents p/(p-2) and p/2. Zero coordinates and
zero directions are retained; there is no off-axis smoothness premise.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Calculus
open HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]

/-- The actual quadratic power form has the original finite Holder bound for every p>2. -/
theorem powerQuad_le_holder {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) :
    powerQuad p v h ≤ powerSum p v ^ ((p - 2) / p) * powerSum p h ^ (2 / p) := by
  let r := p / (p - 2)
  let q := p / 2
  let f := fun i : ι => |v i| ^ (p - 2)
  let g := fun i : ι => h i ^ 2
  have hp0 : 0 < p := by linarith only [hp]
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hr : 1 < r := by dsimp only [r]; apply (lt_div_iff₀ hp2).mpr; linarith
  have hconj : r.HolderConjugate q := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hr, ?_⟩
    dsimp only [r, q]
    field_simp [hp0.ne', hp2.ne']
    <;> ring
  have hf (i : ι) : |f i| ^ r = |v i| ^ p := by
    dsimp only [f]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp only [r]
    field_simp [hp2.ne']
  have hg (i : ι) : |g i| ^ q = |h i| ^ p := by
    dsimp only [g]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.rpow_two,
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp only [q]
    ring
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ f g hconj
  simp only [hf, hg] at hh
  have hhr : 1 / r = (p - 2) / p := by dsimp only [r]; field_simp [hp0.ne', hp2.ne']
  have hhq : 1 / q = 2 / p := by dsimp only [q]; field_simp [hp0.ne']
  rw [hhr, hhq] at hh
  exact hh

end HlawkaSchatten.AboveExponent.Calculus
