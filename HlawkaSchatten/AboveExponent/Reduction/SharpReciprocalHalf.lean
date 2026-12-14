/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.ScalarEnvelopeExponent
public import HlawkaSchatten.AboveExponent.Reduction.SharpData

/-!
# The actual low-exponent sharp reciprocal exceeds one half

The existing weighted inequality is normalized at the same actual
triple. Its cubic upper envelope contradicts a reciprocal at most one half.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The existing weighted inequality gives the original envelope at arbitrary positive input sum. -/
theorem pair_sum_div_input_le_envelope {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p)
    (x y z : ι → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    let S := inputSizeSum (lpNorm p) x y z
    pairSizeSum (lpNorm p) x y z / S ≤ 2 * scalarEnvelopeRoot p (lpNorm p (x + y + z) / S) := by
  let S := inputSizeSum (lpNorm p) x y z
  let c := S⁻¹
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS : 0 < S := add_pos (add_pos (lpNorm_pos hp0 hx) (lpNorm_pos hp0 hy)) (lpNorm_pos hp0 hz)
  have hc : 0 < c := inv_pos.mpr hS
  have hnormal : lpNorm p (c • x) + lpNorm p (c • y) + lpNorm p (c • z) = 1 := by
    simp only [lpNorm_smul hp0, abs_of_pos hc]
    rw [← mul_add, ← mul_add]
    exact inv_mul_cancel₀ hS.ne'
  have h := normalized_pair_sum_le hp (c • x) (c • y) (c • z)
    (smul_ne_zero hc.ne' hx) (smul_ne_zero hc.ne' hy) (smul_ne_zero hc.ne' hz) hnormal
  simp only [← smul_add, lpNorm_smul hp0, abs_of_pos hc] at h
  have hleft : c * lpNorm p (x + y) + c * lpNorm p (x + z) + c * lpNorm p (y + z) =
      pairSizeSum (lpNorm p) x y z / S := by dsimp only [pairSizeSum, c]; ring
  have hright : c * lpNorm p (x + y + z) = lpNorm p (x + y + z) / S := by dsimp only [c]; ring
  rw [hleft, hright] at h
  exact h

/-- The same normalized envelope yields the exact cubic bound at every1<p<=3. -/
theorem pair_sum_cubic_bound {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p) (hp3 : p ≤ 3)
    (x y z : ι → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hT : lpNorm p (x + y + z) = 1) :
    let S := inputSizeSum (lpNorm p) x y z
    pairSizeSum (lpNorm p) x y z ^ 3 ≤ 4 * (S ^ 3 + 1) := by
  let S := inputSizeSum (lpNorm p) x y z
  let P := pairSizeSum (lpNorm p) x y z
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS : 0 < S := add_pos (add_pos (lpNorm_pos hp0 hx) (lpNorm_pos hp0 hy)) (lpNorm_pos hp0 hz)
  have hP : 0 ≤ P := add_nonneg (add_nonneg (lpNorm_nonneg p _) (lpNorm_nonneg p _)) (lpNorm_nonneg p _)
  have henv := pair_sum_div_input_le_envelope hp x y z hx hy hz
  rw [hT] at henv
  have he := scalarEnvelopeRoot_mono_exponent hp0 hp3 (one_div_pos.mpr hS).le
  have hroot : P / (2 * S) ≤ scalarEnvelopeRoot 3 (1 / S) := by
    have htwice := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)
    change P / S ≤ 2 * scalarEnvelopeRoot p (1 / S) at henv
    have heq : P / (2 * S) = (P / S) / 2 := by ring
    rw [heq]
    linarith only [henv, htwice]
  have hcubed := pow_le_pow_left₀ (div_nonneg hP (mul_pos (by norm_num) hS).le) hroot 3
  have hrootpow : scalarEnvelopeRoot 3 (1 / S) ^ 3 = (1 + (1 / S) ^ (3 : ℕ)) / 2 := by
    have h := Real.rpow_inv_natCast_pow (x := (1 + (1 / S) ^ (3 : ℕ)) / 2)
      (n := 3) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
    convert! h using 1 <;> norm_num [scalarEnvelopeRoot, Real.rpow_natCast, one_div]
  rw [hrootpow, div_pow, mul_pow] at hcubed
  have hden : 0 < S ^ 3 := pow_pos hS 3
  have hscaled := mul_le_mul_of_nonneg_right hcubed hden.le
  have hleft : (P ^ 3 / ((2 : ℝ) ^ 3 * S ^ 3)) * S ^ 3 = P ^ 3 / 8 := by
    field_simp [hden.ne']
    ring
  have hright : ((1 + (1 / S) ^ (3 : ℕ)) / 2) * S ^ 3 = (S ^ 3 + 1) / 2 := by
    field_simp [hS.ne']
  rw [hleft, hright] at hscaled
  dsimp only
  nlinarith only [hscaled]

/-- The actual sharp reciprocal exceeds one half throughout the original low interval. -/
theorem sharpReciprocal_gt_half {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3) :
    (1 / 2 : ℝ) < sharpReciprocal p := by
  obtain ⟨Y⟩ := sharpTriple_nonempty hp
  let S := inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  let P := pairSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent, hp]
  have hne (i : Fin 3) : Y.inputs i ≠ 0 := by
    intro h
    have hn := Y.input_pos i
    rw [h, lpNorm_zero (zero_lt_one.trans hp1)] at hn
    exact (lt_irrefl 0) hn
  have htotal : lpNorm p (Y.inputs 0 + Y.inputs 1 + Y.inputs 2) = 1 := by
    simpa only [stationarityTotal, Fin.sum_univ_three] using Y.total_one
  have hcube := pair_sum_cubic_bound hp1 hp3 (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
    (hne 0) (hne 1) (hne 2) htotal
  have hS3 : S ≤ 3 := by
    dsimp only [S, inputSizeSum]
    linarith only [Y.input_le_one 0, Y.input_le_one 1, Y.input_le_one 2]
  have hS : 1 < S := Y.input_sum_gt_one
  have hcost : P = (2 - sharpReciprocal p) * S + sharpReciprocal p := by
    have hh := Y.cost_eq
    rw [Y.total_one, mul_one] at hh
    exact hh
  by_contra hn
  have hl : sharpReciprocal p ≤ 1 / 2 := le_of_not_gt hn
  have hnonneg := mul_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hS).le
  have hP : (3 * S + 1) / 2 ≤ P := by nlinarith only [hcost, hnonneg]
  exact cubic_envelope_half_contradiction hS hS3 hP hcube

end HlawkaSchatten.AboveExponent
