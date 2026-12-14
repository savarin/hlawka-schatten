/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.MainSupportLower

/-!
# Original strict vertex weighting and target identities

Closed barycentric weights retain strict support at every vertex.
Only the common primal features and the actual own-size combination
are used; there is no averaging of sharp triples.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Strict original vertex bounds survive every nonnegative unit-sum combination, including zeros. -/
theorem original_finite_strict_weighted_bounds {ι : Type*} [Fintype ι]
    (w x X : ι → ℝ) (hw0 : ∀ v, 0 ≤ w v) (hw : (∑ v, w v) = 1)
    (hlt : ∀ v, x v < X v) : (∑ v, w v * x v) < ∑ v, w v * X v := by
  have hs : (0 : ℝ) < ∑ v, w v := by rw [hw]; norm_num
  obtain ⟨v, hv, hpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun i _ => hw0 i)).mp hs
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hlt i).le (hw0 i))
    ⟨v, hv, mul_lt_mul_of_pos_left (hlt v) hpos⟩

/-- The original supported targets combine with the SAME unit-sum vertex weights. -/
theorem original_vertex_target_mix {ι : Type*} [Fintype ι]
    (w S B : ι → ℝ) (ell : ℝ) (hw : (∑ v, w v) = 1) :
    (∑ v, w v * ((2 - ell) * S v + ell + B v)) =
      (2 - ell) * (∑ v, w v * S v) + ell + ∑ v, w v * B v := by
  have hmain : (∑ v, w v * ((2 - ell) * S v)) = (2 - ell) * (∑ v, w v * S v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hconstant : (∑ v, w v * ell) = ell := by rw [← Finset.sum_mul, hw, one_mul]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hmain, hconstant]

/-- The actual own-size sum is exactly the SAME weighted sum of original vertex size sums. -/
theorem SharpTriple.original_vertex_size_identity {p : ℝ} {ι : Type*} [Fintype ι]
    (Y : SharpTriple p) (w : ι → ℝ) (n : ι → Fin 3 → ℝ)
    (hn : ∀ j, lpNorm p (Y.inputs j) = ∑ v, w v * n v j) :
    inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) =
      ∑ v, w v * (∑ j : Fin 3, n v j) := by
  simp only [inputSizeSum]
  rw [hn 0, hn 1, hn 2]
  simp only [Fin.sum_univ_three, mul_add, Finset.sum_add_distrib]

end HlawkaSchatten.AboveExponent
