/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Foundation.Defs
public import HlawkaSchatten.DiagonalConstruction.ScalarBounds

/-!
# Reciprocal lower bounds and the normalized envelope

The existing weighted scalar argument already proves the vector power
inequality, including zero members. These adapters give the cost notation
and the positive reciprocal bound used by the compactness argument.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The rough global inequality gives a positive lower bound for every admissible gap quotient. -/
theorem reciprocalGap_lower_bound {p : ℝ} (hp : 1 < p) (x y z : ι → ℝ)
    (hD : 0 < tripleGap (lpNorm p) x y z) :
    1 / p ≤ pairGapSum (lpNorm p) x y z / tripleGap (lpNorm p) x y z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply (div_le_div_iff₀ hp0 hD).2
  nlinarith [lp_hlawka_le_exponent hp x y z]

/-- A zero input makes the two deficits identical, without any quotient or normalization. -/
theorem pairGapSum_eq_tripleGap_of_zero_input {p : ℝ} (hp : 1 < p) (x y z : ι → ℝ)
    (hzero : x = 0 ∨ y = 0 ∨ z = 0) :
    pairGapSum (lpNorm p) x y z = tripleGap (lpNorm p) x y z := by
  rcases hzero with hx | hy | hz
  · subst x
    simp only [pairGapSum, pairGap, tripleGap, zero_add, add_zero,
      lpNorm_zero (zero_lt_one.trans hp)]
    ring
  · subst y
    simp only [pairGapSum, pairGap, tripleGap, zero_add, add_zero,
      lpNorm_zero (zero_lt_one.trans hp)]
    ring
  · subst z
    simp only [pairGapSum, pairGap, tripleGap, zero_add, add_zero,
      lpNorm_zero (zero_lt_one.trans hp)]
    ring

/-- The existing normalized Jensen envelope in the cost notation. -/
theorem pairSizeSum_le_normalizedEnvelope {p : ℝ} (hp : 1 < p) (x y z : ι → ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hS : inputSizeSum (lpNorm p) x y z = 1) :
    pairSizeSum (lpNorm p) x y z ≤
      2 * scalarEnvelopeRoot p (lpNorm p (x + y + z)) := by
  exact normalized_pair_sum_le hp x y z hx hy hz hS

/-- The secant lower bound uses a strictly positive denominator and excludes its raw endpoint value. -/
theorem normalizedSecant_le_gapQuotient {p : ℝ} (hp : 1 < p) (x y z : ι → ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hS : inputSizeSum (lpNorm p) x y z = 1) (hT : lpNorm p (x + y + z) < 1) :
    2 * (1 - scalarEnvelopeRoot p (lpNorm p (x + y + z))) /
        (1 - lpNorm p (x + y + z)) ≤
      pairGapSum (lpNorm p) x y z / tripleGap (lpNorm p) x y z := by
  have hP := pairSizeSum_le_normalizedEnvelope hp x y z hx hy hz hS
  rw [pairGapSum_eq_cost, tripleGap_eq_cost, hS]
  apply div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hT.le)
  linarith

end HlawkaSchatten.AboveExponent
