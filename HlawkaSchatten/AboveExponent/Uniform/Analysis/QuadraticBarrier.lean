/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic

/-! Compose the two lower-degree signs over the reals, without expanding their product polynomial. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

/-- The public concrete caller must supply all five premises from its actual data and closed domain. -/
theorem quadratic_barrier_positive {A1 E W K d : ℝ}
    (hA1 : 0 ≤ A1) (hE : 0 < E) (hd : 0 < d)
    (hF : 0 < W * E - A1) (hG : 0 < K - d * W ^ 2) :
    0 < K * E ^ 2 - d * A1 ^ 2 := by
  have hSum : 0 < W * E + A1 := by linarith only [hF, hA1]
  have hSquare : A1 ^ 2 < (W * E) ^ 2 := by
    nlinarith only [mul_pos hF hSum]
  have hG' : d * W ^ 2 < K := by linarith only [hG]
  have hFinal : d * A1 ^ 2 < K * E ^ 2 := by
    calc
      d * A1 ^ 2 < d * (W * E) ^ 2 := mul_lt_mul_of_pos_left hSquare hd
      _ = (d * W ^ 2) * E ^ 2 := by ring
      _ < K * E ^ 2 := mul_lt_mul_of_pos_right hG' (sq_pos_of_pos hE)
  linarith only [hFinal]

theorem quadratic_barrier_weight_positive {A1 E W : ℝ}
    (hA1 : 0 ≤ A1) (hE : 0 < E) (hF : 0 < W * E - A1) : 0 < W := by
  by_contra hn
  have hp : W * E ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hE.le
  linarith only [hF, hA1, hp]

theorem pair_endpoint_factor_positive {p T k L Q : ℝ}
    (hp : 0 < p) (hDomain : 0 < Q - k) (hT : Q ≤ T) (hk : 0 ≤ k) (hL : 0 ≤ L) :
    0 < p * T - k * (p - L) := by
  have hbase : 0 < T - k := by linarith only [hDomain, hT]
  have hmain := mul_pos hp hbase
  have htail := mul_nonneg hk hL
  nlinarith only [hmain, htail]

end HlawkaSchatten.AboveExponent.Uniform
