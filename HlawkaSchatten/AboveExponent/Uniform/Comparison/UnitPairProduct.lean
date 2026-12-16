/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairReference
public import HlawkaSchatten.AboveExponent.Comparison.SmallPairUnitPhysical
public import HlawkaSchatten.AboveExponent.Comparison.LargePairUnitPhysical
public import HlawkaSchatten.AboveExponent.Comparison.SupportNonnegative

/-! The audited pair theorem at the same literal scalar trial, without a legacy template. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

/-- Scalar endpoint payments are explicit here and are discharged by the literal-row consumers. -/
theorem scalar_unit_pair_product {p r V K : ℝ}
    (hp : (27 / 10 : ℝ) ≤ p) (hpU : p ≤ 17 / 4) (hr : 0 < r) (hrU : r < 3 / 20)
    (hVlow : (17 / 25 : ℝ) ≤ V) (hVupper : V ≤ 7 / 10)
    (hsmallDomain : (2 : ℝ) ^ (1 / p) * r ≤ (3 / 10 : ℝ) / largePairB p (3 / 10))
    (hsmallPay : smallPairCoefficient p r (scalarReferenceC p r) (3 / 10) / scalarPairLength p r ≤ K)
    (hlargePay : max (largePairK1 p r (scalarReferenceC p r) ((2 : ℝ) ^ (1 / p)) (3 / 10))
      (largePairK1 p r (scalarReferenceC p r) ((2 : ℝ) ^ (1 / p)) V) / scalarPairLength p r ≤ K)
    (hR : 0 < largePairR p r (scalarReferenceC p r) ((2 : ℝ) ^ (1 / p)) (3 / 10))
    (hd : 0 < largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10))
    (hG : 2 * r ^ (p - 1) ≤ (2 : ℝ) ^ (1 / p) * scalarReferenceC p r * (3 / 10 : ℝ) ^ (p - 1))
    (hL : largePairL p r ((2 : ℝ) ^ (1 / p)) (3 / 10) ≤ 11 * (p - 2) / 20)
    (n : ℝ) (hn : 0 < n) (v : Fin 3 → ℝ) (hv : powerSum p v = 1) (hb : 0 < v 0)
    (hTV : pairOffNorm p v ≤ V) :
    normSupportDefect p (n • v) (scalarPairLength p r • largePairReference r (scalarReferenceC p r)) ^ 2 ≤
      K * normSupportDefect p (scalarPairLength p r • largePairReference r (scalarReferenceC p r)) (n • v) *
        ((n * (v 1 - r * v 0)) ^ 2 + (n * (v 2 - r * v 0)) ^ 2) := by
  have hp2 : 2 < p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have hC := scalarPairReference_positive (p := p) hr.le
  have hm := scalarPairLength_positive (p := p) hr.le
  have hvnorm : lpNorm p v = 1 := by change powerSum p v ^ (1 / p) = 1; rw [hv, Real.one_rpow]
  have hrnorm := largePairReference_norm hp0 hr.le
    (show scalarReferenceC p r = (1 + 2 * r ^ p) ^ (-1 / p) by rfl)
  have hnV : 0 < lpNorm p (n • v) := by
    rw [lpNorm_smul hp0, hvnorm, abs_of_pos hn, mul_one]
    exact hn
  have hmY : 0 < lpNorm p (scalarPairLength p r • largePairReference r (scalarReferenceC p r)) := by
    rw [lpNorm_smul hp0, hrnorm, abs_of_pos hm, mul_one]
    exact hm
  have hreverse := normSupportDefect_nonneg hp2
    (scalarPairLength p r • largePairReference r (scalarReferenceC p r)) (n • v) hmY hnV
  have hZ : 0 ≤ (n * (v 1 - r * v 0)) ^ 2 + (n * (v 2 - r * v 0)) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hT : pairOffNorm p v ≤ (3 / 10 : ℝ)
  · have hs := normSupportDefect_unit_small_pair_sq_le hp2 hpU
      (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) < 1)
      hr.le hC hn hm v hv hb hT hsmallDomain
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmallPay hreverse) hZ)
  · have hTQ : (3 / 10 : ℝ) ≤ pairOffNorm p v := (lt_of_not_ge hT).le
    have hs := normSupportDefect_unit_large_pair_sq_le hp hpU hr hrU
      (show scalarReferenceC p r = (1 + 2 * r ^ p) ^ (-1 / p) by rfl)
      hVlow hVupper hR hd hG hL v hv hb hTQ hTV hn hm
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlargePay hreverse) hZ)

end HlawkaSchatten.AboveExponent.Uniform
