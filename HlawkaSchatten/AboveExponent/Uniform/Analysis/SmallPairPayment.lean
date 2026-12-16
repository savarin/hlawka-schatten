/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.SmallPairUnitPhysical

/-! Whole small-pair coefficient payments from an enclosing power and the two original signs. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

noncomputable def smallPairJ (p r q : ℝ) : ℝ :=
  if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
  else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2))

theorem small_pair_denominator_lower {p Q U : ℝ} (hp : 0 < p)
    (hQ : 0 < Q) (hQ1 : Q < 1) (hU : Q ^ p ≤ U) (hU1 : U < 1) :
    (1 - U) ^ 2 ≤ largePairB p Q ^ (2 * p - 1) := by
  have hQp : Q ^ p < 1 := Real.rpow_lt_one hQ.le hQ1 hp
  have hb := largePairB_pos hp hQ hQ1
  have hb1 : largePairB p Q ≤ 1 := by
    apply Real.rpow_le_one (by linarith only [hQp]) _ (one_div_pos.mpr hp).le
    have hQp0 := Real.rpow_nonneg hQ.le p
    linarith only [hQp0]
  have hsq : (1 - U) ^ 2 ≤ (1 - Q ^ p) ^ 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ (1 - U) + (1 - Q ^ p) by linarith only [hU1, hQp])
    nlinarith only [h]
  calc
    _ ≤ (1 - Q ^ p) ^ 2 := hsq
    _ = (largePairB p Q ^ p) ^ 2 := by rw [largePairB_rpow hp hQ hQ1]
    _ = largePairB p Q ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
      congr 1
      norm_num
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)

theorem small_pair_coefficient_payment {p r C Q U rho rb j v z : ℝ}
    (hp : 2 < p) (hr : 0 ≤ r) (hC : 0 < C) (hQ : 0 < Q) (hQ1 : Q < 1)
    (hU : Q ^ p ≤ U) (hU1 : U < 1) (hrho : 0 ≤ rho)
    (hfactor : (if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) ≤ rho)
    (hpower : r ^ (p - 2) ≤ rb) (hJ : smallPairJ p r (Q / largePairB p Q) ≤ j)
    (hv : 0 ≤ v) (hz : 0 < z)
    (hRpaid : z * rho * ((7 / 4 : ℝ) * (p - 1) ^ 2 * rb / p) < 4 * v * (1 - U) ^ 2)
    (hJpaid : z * rho * j < 4 * v * (1 - U) ^ 2) :
    C * smallPairCoefficient p r C Q ≤ 4 * v / z := by
  let R : ℝ := (7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p
  let J : ℝ := smallPairJ p r (Q / largePairB p Q)
  let Rh : ℝ := (7 / 4 : ℝ) * (p - 1) ^ 2 * rb / p
  let a : ℝ := if p ≤ 17 / 5 then 1 else 17 / 14
  let D : ℝ := largePairB p Q ^ (2 * p - 1)
  have hp0 : 0 < p := by linarith only [hp]
  have hb := largePairB_pos hp0 hQ hQ1
  have hD : 0 < D := Real.rpow_pos_of_pos hb _
  have hDen : (1 - U) ^ 2 ≤ D := small_pair_denominator_lower hp0 hQ hQ1 hU hU1
  have hR : R ≤ Rh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpower (by positivity)) hp0.le
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hmax0 : 0 ≤ max R J := hR0.trans (le_max_left _ _)
  have hmax := max_le_max hR hJ
  have hnum : a * max R J ≤ rho * max Rh j :=
    mul_le_mul hfactor hmax hmax0 hrho
  have hpaid : rho * max Rh j < (4 * v * (1 - U) ^ 2) / z := by
    rcases le_total Rh j with hle | hle
    · rw [max_eq_right hle]
      apply (lt_div_iff₀ hz).mpr
      nlinarith only [hJpaid]
    · rw [max_eq_left hle]
      apply (lt_div_iff₀ hz).mpr
      nlinarith only [hRpaid]
  have hscale := mul_le_mul_of_nonneg_left hDen (div_nonneg (by positivity : 0 ≤ 4 * v) hz.le)
  have hupper : a * max R J ≤ (4 * v / z) * D := by
    have h := hnum.trans hpaid.le
    have he : (4 * v * (1 - U) ^ 2) / z = (4 * v / z) * (1 - U) ^ 2 := by ring
    rw [he] at h
    exact h.trans hscale
  have he : C * smallPairCoefficient p r C Q = (a * max R J) / D := by
    dsimp only [smallPairCoefficient, a, R, J, D, smallPairJ]
    field_simp [hC.ne', (Real.rpow_pos_of_pos hb (2 * p - 1)).ne']
    <;> ring
  rw [he]
  exact (div_le_iff₀ hD).mpr hupper

end HlawkaSchatten.AboveExponent.Uniform
