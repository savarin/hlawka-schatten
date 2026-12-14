/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairUniformL

/-! # The original Q slope guard bounds the actual reference ratio -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem inverse_tangent {b s : ℝ} (hb : 0 < b) (hs : 1 ≤ s) :
    1 + s * (1 - b) ≤ b ^ (-s) := by
  have hi : 0 < b⁻¹ := inv_pos.mpr hb
  have hh := one_add_mul_self_le_rpow_one_add
    (show -(1 : ℝ) ≤ b⁻¹ - 1 by linarith) hs
  rw [show 1 + (b⁻¹ - 1) = b⁻¹ by ring, ← Real.rpow_neg_eq_inv_rpow] at hh
  have hrec : 1 - b ≤ b⁻¹ - 1 := by
    have he : 2 - b ≤ b⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hb).2
      nlinarith only [sq_nonneg (b - 1)]
    linarith only [he]
  have hm := mul_le_mul_of_nonneg_left hrec (by linarith only [hs] : 0 ≤ s)
  linarith only [hm, hh]

private theorem ratio_le {b s L : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hs : 1 ≤ s) (hL : 0 ≤ L) (hLs : L ≤ s) :
    L * b ^ s / (1 + L * b ^ (s + 1)) ≤ L / (1 + L) := by
  have hmul := mul_le_mul_of_nonneg_right hLs (sub_nonneg.mpr hb1)
  have hh : 1 + L * (1 - b) ≤ b ^ (-s) := by
    linarith only [hmul, inverse_tangent hb hs]
  have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hb.le s)
  have hpow : b ^ s * b ^ (-s) = 1 := by
    rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
  have hprev : b ^ (s + 1) = b ^ s * b := Real.rpow_add_one hb.ne' s
  rw [hpow] at hm
  have h1 : 0 < 1 + L := by linarith only [hL]
  have h2 : 0 < 1 + L * b ^ (s + 1) := by positivity
  apply (div_le_div_iff₀ h2 h1).2
  rw [hprev]
  have hx : b ^ s * (1 + L) ≤ 1 + L * (b ^ s * b) := by nlinarith only [hm]
  nlinarith only [mul_le_mul_of_nonneg_left hx hL]

/-- The original upper bound on L(Q) gives the reference ratio used by the angular estimate. -/
theorem largePair_reference_ratio_bound {p r κ : ℝ} (hp : (27 / 10 : ℝ) ≤ p)
    (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hd : 0 < largePairD p r κ (3 / 10))
    (hLU : largePairL p r κ (3 / 10) ≤ 11 * (p - 2) / 20) :
    κ * r / (3 / 10 : ℝ) ≤ (p - 2) / (p - 2 + 20 / 11) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hQ : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  let b := largePairB p (3 / 10)
  let L := largePairL p r κ (3 / 10)
  let z := κ * r / (3 / 10 : ℝ)
  have hb : 0 < b := largePairB_pos hp0 hQ hQ1
  have hb1 : b ≤ 1 := (largePairB_tangent (by linarith only [hp]) hQ hQ1).trans
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hQ.le p) hp0.le))
  have hL : 0 ≤ L := by
    dsimp only [L, largePairL]
    exact div_nonneg (mul_nonneg hκ hr)
      (mul_pos (mul_pos hQ (Real.rpow_pos_of_pos hb _)) hd).le
  have hLs : L ≤ p - 1 := by dsimp only [L]; linarith only [hLU, hp]
  have hbprod : b ^ (p - 1) * b = b ^ p := by
    rw [← Real.rpow_add_one hb.ne', show p - 1 + 1 = p by ring]
  have hrel : L * b ^ (p - 1) * (1 - b * z) = z := by
    have hden : (3 / 10 : ℝ) * b ^ (p - 1) * largePairD p r κ (3 / 10) ≠ 0 :=
      (mul_pos (mul_pos hQ (Real.rpow_pos_of_pos hb _)) hd).ne'
    have he := (div_eq_iff hden).1
      (rfl : L = κ * r / ((3 / 10 : ℝ) * b ^ (p - 1) * largePairD p r κ (3 / 10)))
    have hdEq : largePairD p r κ (3 / 10) = 1 - b * z := by
      dsimp only [largePairD, largePairV, b, z]
      ring
    have hz : (3 / 10 : ℝ) * z = κ * r := by dsimp only [z]; ring
    rw [hdEq] at he
    nlinarith only [he, hz]
  have he : z = L * b ^ (p - 1) / (1 + L * b ^ p) := by
    apply (eq_div_iff (show 1 + L * b ^ p ≠ 0 by positivity)).2
    rw [← hbprod]
    nlinarith only [hrel]
  have hh := ratio_le hb hb1 (by linarith only [hp] : 1 ≤ p - 1) hL hLs
  rw [show p - 1 + 1 = p by ring] at hh
  rw [← he] at hh
  refine hh.trans ?_
  have hden : 0 < p - 2 + (20 / 11 : ℝ) := by linarith only [hp]
  apply (div_le_div_iff₀ (by linarith only [hL] : 0 < 1 + L) hden).2
  dsimp only [L]
  nlinarith only [hLU]

end HlawkaSchatten.AboveExponent
