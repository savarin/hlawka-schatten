/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Foundation.Defs
public import HlawkaSchatten.DiagonalConstruction.CyclicWitness

/-!
# Necessary lower bounds for a real Hlawka constant

The triple `u, -u, 0`, with `u = (1, 0, 0)`, forces the constant to be at
least one. The cyclic triples force it to be at least the cyclic maximum.
Both witnesses survive restriction from any real coordinate dimension at
least three. Neither bound uses the sharp upper inequality.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- The first coordinate unit vector in dimension three. -/
def threeUnitVector : Fin 3 → ℝ := ![1, 0, 0]

/-- The explicit unit vector has coordinate norm one for every positive exponent. -/
@[simp]
theorem lpNorm_threeUnitVector {p : ℝ} (hp : 0 < p) :
    lpNorm p threeUnitVector = 1 := by
  simp [lpNorm, threeUnitVector, Fin.sum_univ_three, hp.ne']

/-- The opposite-vector witness forces every real constant to be at least one. -/
theorem one_le_of_real_constant {p C : ℝ} (hp : 0 < p) {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C) : 1 ≤ C := by
  have h3 := hasHlawkaConstant_fin_three_of_ge hp hn hC
  have h := h3 threeUnitVector (-threeUnitVector) 0
  simp [tripleGap, pairGapSum, pairGap, lpNorm_zero hp, lpNorm_threeUnitVector hp] at h
  linarith

/-- The existing attained cyclic maximum is a lower bound in every dimension at least three. -/
theorem cyclicConstant_le_of_real_constant {p C : ℝ} (hp : 1 < p) {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C) : cyclicConstant p ≤ C := by
  obtain ⟨t, ht, heq⟩ := cyclic_maximum_attained hp
  rw [← heq]
  exact cyclicRatio_le_of_real_constant hp
    (hasHlawkaConstant_fin_three_of_ge (zero_lt_one.trans hp) hn hC) (by linarith [ht.1])

/-- Together the two witnesses bound any admissible constant by `max 1 K`. -/
theorem max_one_cyclicConstant_le_of_real_constant {p C : ℝ} (hp : 1 < p) {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C) :
    max 1 (cyclicConstant p) ≤ C := by
  exact max_le (one_le_of_real_constant (zero_lt_one.trans hp) hn hC)
    (cyclicConstant_le_of_real_constant hp hn hC)

end HlawkaSchatten.AboveExponent
