/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairPhysical
public import HlawkaSchatten.AboveExponent.Comparison.GraphSupport

/-! # The original large-pair comparison at the actual two physical lengths -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- Actual own-length scaling keeps the reverse defect's own norm and the whole physical error. -/
theorem normSupportDefect_large_pair_scaled_sq_le {p r C κ V T x y n m : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < (3 / 20 : ℝ))
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) (hκeq : κ = (2 : ℝ) ^ (1 / p))
    (hV : (17 / 25 : ℝ) ≤ V) (hVU : V ≤ 7 / 10)
    (hRQ : 0 < largePairR p r C κ (3 / 10)) (hdQ : 0 < largePairD p r κ (3 / 10))
    (hguard : 2 * r ^ (p - 1) ≤ κ * C * (3 / 10 : ℝ) ^ (p - 1))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20)
    (hT : (3 / 10 : ℝ) ≤ T) (hTV : T ≤ V) (hunit : |x| ^ p + |y| ^ p = 1)
    (hn : 0 < n) (hm : 0 < m) :
    normSupportDefect p (n • largePairVector p T x y) (m • largePairReference r C) ^ 2 ≤
      (max (largePairK1 p r C κ (3 / 10)) (largePairK1 p r C κ V) / m) *
        normSupportDefect p (m • largePairReference r C) (n • largePairVector p T x y) *
        ((n * (T * x - largePairB p T * r)) ^ 2 + (n * (T * y - largePairB p T * r)) ^ 2) := by
  have hbase := normSupportDefect_large_pair_sq_le hp hpU hr hrU hCeq hκeq hV hVU
    hRQ hdQ hguard hLU hT hTV hunit
  have hpaid := mul_le_mul_of_nonneg_left hbase (sq_nonneg n)
  rw [normSupportDefect_pos_smul (by linarith only [hp] : 0 < p) hn hm,
    normSupportDefect_pos_smul (by linarith only [hp] : 0 < p) hm hn]
  convert! hpaid using 1 <;> field_simp [hm.ne'] <;> ring

end HlawkaSchatten.AboveExponent
