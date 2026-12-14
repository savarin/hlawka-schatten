/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.SmallPairUnitPhysical
public import HlawkaSchatten.AboveExponent.Comparison.LargePairUnitPhysical
public import HlawkaSchatten.AboveExponent.Comparison.SupportNonnegative
public import HlawkaSchatten.AboveExponent.Comparison.ReferencePairBinding

/-! # The same cyclic pair product bound for every original endpoint mode -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set

theorem cyclic_unit_pair_product {p tau V K : ℝ}
    (hp : (27/10 : ℝ) ≤ p) (hpU : p ≤ (17/4 : ℝ)) (ht : tau ∈ Ioo (7/10 : ℝ) 1)
    (hVlow : (17/25 : ℝ) ≤ V) (hVupper : V ≤ (7/10 : ℝ))
    (hsmallDomain : (2 : ℝ)^(1/p)*(normalizedModel p tau 0).r ≤ (3/10 : ℝ)/largePairB p (3/10))
    (hsmallPay : smallPairCoefficient p (normalizedModel p tau 0).r (normalizedModel p tau 0).C (3/10)/
      (normalizedModel p tau 0).PStar ≤ K)
    (hlargePay : max (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
      ((2 : ℝ)^(1/p)) (3/10)) (largePairK1 p (normalizedModel p tau 0).r (normalizedModel p tau 0).C
        ((2 : ℝ)^(1/p)) V)/(normalizedModel p tau 0).PStar ≤ K)
    (hR : 0 < largePairR p (normalizedModel p tau 0).r (normalizedModel p tau 0).C ((2 : ℝ)^(1/p)) (3/10))
    (hd : 0 < largePairD p (normalizedModel p tau 0).r ((2 : ℝ)^(1/p)) (3/10))
    (hG : 2*(normalizedModel p tau 0).r^(p-1) ≤
      (2 : ℝ)^(1/p)*(normalizedModel p tau 0).C*(3/10 : ℝ)^(p-1))
    (hL : largePairL p (normalizedModel p tau 0).r
      ((2 : ℝ)^(1/p)) (3/10) ≤ 11*(p-2)/20)
    (n : ℝ) (hn : 0 < n) (v : Fin 3 → ℝ) (hv : powerSum p v = 1) (hb : 0 < v 0)
    (hTV : pairOffNorm p v ≤ V) :
    let cy := normalizedModel p tau 0
    normSupportDefect p (n • v) (cy.PStar • largePairReference cy.r cy.C)^2 ≤
      K*normSupportDefect p (cy.PStar • largePairReference cy.r cy.C) (n • v)*
        ((n*(v 1-cy.r*v 0))^2+(n*(v 2-cy.r*v 0))^2) := by
  let cy := normalizedModel p tau 0
  have hp2 : 2 < p := by linarith only [hp]
  have hp0 : 0 < p := by linarith only [hp]
  have ht0 : 0 < tau := by linarith only [ht.1]
  have htHalf : tau ∈ Ioo (1/2 : ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
  have hr : 0 < cy.r := by change 0 < (1-tau)/2; linarith only [ht.2]
  have hrU : cy.r < (3/20 : ℝ) := by change (1-tau)/2 < 3/20; linarith only [ht.1]
  have hC : 0 < cy.C := by
    change 0 < (1+2*cy.r^p)^(-1/p)
    exact Real.rpow_pos_of_pos (by positivity) _
  have hm : 0 < cy.PStar := by
    rw [normalized_reference_pair_length hp2 htHalf]
    exact (cyclicReference_norms hp2 htHalf).2.2.1
  have hpay := And.intro hsmallPay hlargePay
  have hvnorm : lpNorm p v = 1 := by change powerSum p v^(1/p)=1; rw [hv, Real.one_rpow]
  have hrnorm := largePairReference_norm hp0 hr.le (show cy.C = (1+2*cy.r^p)^(-1/p) by rfl)
  have hnV : 0 < lpNorm p (n • v) := by rw [lpNorm_smul hp0, hvnorm, abs_of_pos hn, mul_one]; exact hn
  have hmY : 0 < lpNorm p (cy.PStar • largePairReference cy.r cy.C) := by
    rw [lpNorm_smul hp0, hrnorm, abs_of_pos hm, mul_one]
    exact hm
  have hreverse := normSupportDefect_nonneg hp2 (cy.PStar • largePairReference cy.r cy.C) (n • v) hmY hnV
  have hZ : 0 ≤ (n*(v 1-cy.r*v 0))^2+(n*(v 2-cy.r*v 0))^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hT : pairOffNorm p v ≤ (3/10 : ℝ)
  · have hs := normSupportDefect_unit_small_pair_sq_le hp2 hpU
      (by norm_num : (0 : ℝ) < 3/10) (by norm_num : (3/10 : ℝ) < 1) hr.le hC hn hm v hv hb hT hsmallDomain
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay.1 hreverse) hZ)
  · have hTQ : (3/10 : ℝ) ≤ pairOffNorm p v := (lt_of_not_ge hT).le
    have hs := normSupportDefect_unit_large_pair_sq_le hp hpU hr hrU
      (show cy.C = (1+2*cy.r^p)^(-1/p) by rfl) hVlow
      hVupper hR hd hG hL v hv hb hTQ hTV hn hm
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpay.2 hreverse) hZ)

end HlawkaSchatten.AboveExponent
