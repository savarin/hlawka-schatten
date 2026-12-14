/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.OneTSupportInterpolation

/-!
# Exact polynomial payment of the original one-positive-column side bound

The original two AM-GM estimates are written as nonnegative polynomial
products. The same original coefficient guards suffice, without radicals.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original cubic AM-GM barrier follows from exact cubic and squared coefficient tests. -/
theorem oneT_cubic_barrier {M N A B sigma R : ℝ} (hM : 0 < M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hMcube : 64 * A ^ 3 ≤ 243 * M)
    (hNsquare : B ^ 2 ≤ N) (hcoeff : 1 < A + B + sigma) (hR : 0 ≤ R) :
    (1 - sigma) * R ^ 2 < M + N * R + R ^ 3 := by
  rcases eq_or_lt_of_le hR with he | he
  · subst R
    nlinarith only [hM]
  · have hSOS := mul_nonneg (sq_nonneg (9 * R - 8 * A))
      (by linarith only [hR, hA] : 0 ≤ 9 * R + 4 * A)
    have hid : (9 * R - 8 * A) ^ 2 * (9 * R + 4 * A) =
        729 * R ^ 3 - 972 * A * R ^ 2 + 256 * A ^ 3 := by ring
    have hfirst : A * R ^ 2 ≤ M + (3 / 4) * R ^ 3 := by
      nlinarith only [hSOS, hid, hMcube]
    have hSOS2 := mul_nonneg hR (sq_nonneg (R - 2 * B))
    have hNs := mul_le_mul_of_nonneg_right hNsquare hR
    have hsecond : B * R ^ 2 ≤ N * R + (1 / 4) * R ^ 3 := by
      nlinarith only [hSOS2, hNs]
    have hstrict := mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos he)
    nlinarith only [hfirst, hsecond, hstrict]

/-- The original side cubic is strict for every nonnegative R under its unchanged exact coefficient guards. -/
theorem oneT_side_cubic_bound {a b c D A B R : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hcb : c < b)
    (hD : 0 < D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMcube : 64 * A ^ 3 ≤ 243 * (D * (b ^ 2 - c ^ 2) / (2 * a ^ 3)))
    (hNsquare : B ^ 2 ≤ D * b / a ^ 2) (hcoeff : 1 < A + B + D / (2 * a)) (hR : 0 ≤ R) :
    2 * a ^ 3 * R ^ 2 * (1 - R) < D * ((b + a * R) ^ 2 - c ^ 2) := by
  let M := D * (b ^ 2 - c ^ 2) / (2 * a ^ 3)
  let N := D * b / a ^ 2
  let sigma := D / (2 * a)
  have hb : 0 < b := hc.trans_lt hcb
  have hbase : 0 < b ^ 2 - c ^ 2 := by
    have hh := mul_pos (sub_pos.mpr hcb) (add_pos_of_pos_of_nonneg hb hc)
    nlinarith only [hh]
  have hM : 0 < M := div_pos (mul_pos hD hbase) (mul_pos (by norm_num) (pow_pos ha 3))
  have hbar := oneT_cubic_barrier hM hA hB hMcube hNsquare hcoeff hR
  have hid : D * ((b + a * R) ^ 2 - c ^ 2) - 2 * a ^ 3 * R ^ 2 * (1 - R) =
      2 * a ^ 3 * (M + N * R + R ^ 3 - (1 - sigma) * R ^ 2) := by
    dsimp only [M, N, sigma]
    field_simp [ha.ne']
    <;> ring
  have hpos := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos ha 3)) (sub_pos.mpr hbar)
  nlinarith only [hid, hpos]

end HlawkaSchatten.AboveExponent
