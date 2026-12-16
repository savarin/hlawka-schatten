/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.StationaryAlgebra

/-! The coefficient lower bounds preserve the joint scalar dependence
and allow a negative proposed lower R. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem stationary_coefficient_products {a u c T R : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hT : 0 < 1 + T) :
    stationaryInputCoefficient u c T R * u = c * (1 - R) / (1 + T) ∧
      stationaryTotalCoefficient a c T R * a = c * (T + (2 + T) * R) / (1 + T) := by
  constructor <;> simp only [stationaryInputCoefficient, stationaryTotalCoefficient] <;>
    field_simp [ha.ne', hu.ne', hT.ne'] <;> ring

theorem total_fraction_lower {Tlo T Rl R : ℝ}
    (hTlo : 0 ≤ Tlo) (hT : Tlo ≤ T) (hRl : Rl ≤ R) (hR1 : R ≤ 1) :
    (Tlo + (2 + Tlo) * Rl) / (1 + Tlo) ≤ (T + (2 + T) * R) / (1 + T) := by
  have hdL : 0 < 1 + Tlo := by linarith only [hTlo]
  have hdT : 0 < 1 + T := by linarith only [hTlo, hT]
  have hFirst : (Tlo + (2 + Tlo) * Rl) / (1 + Tlo) ≤
      (Tlo + (2 + Tlo) * R) / (1 + Tlo) := by
    apply div_le_div_of_nonneg_right _ hdL.le
    exact add_le_add (le_refl Tlo)
      (mul_le_mul_of_nonneg_left hRl (show 0 ≤ (2 : ℝ) + Tlo by linarith only [hTlo]))
  have hSecond : (Tlo + (2 + Tlo) * R) / (1 + Tlo) ≤
      (T + (2 + T) * R) / (1 + T) := by
    apply (div_le_div_iff₀ hdL hdT).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hR1)]
  exact hFirst.trans hSecond

theorem stationary_coefficient_lower_bounds {a u c c0 T Tlo Th R Rl Rh : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc0 : 0 ≤ c0) (hc : c0 ≤ c)
    (hTlo : 0 ≤ Tlo) (hTL : Tlo ≤ T) (hTH : T ≤ Th)
    (hRL : Rl ≤ R) (hRH : R ≤ Rh) (hRh1 : Rh ≤ 1)
    (hNumerator : 0 ≤ Tlo + (2 + Tlo) * Rl) :
    c0 * (1 - Rh) / (1 + Th) ≤ stationaryInputCoefficient u c T R * u ∧
      c0 * (Tlo + (2 + Tlo) * Rl) / (1 + Tlo) ≤ stationaryTotalCoefficient a c T R * a := by
  have hcPos : 0 ≤ c := hc0.trans hc
  have hTp : 0 < 1 + T := by linarith only [hTlo, hTL]
  have hThp : 0 < 1 + Th := by linarith only [hTlo, hTL, hTH]
  have hTlp : 0 < 1 + Tlo := by linarith only [hTlo]
  have hR1 : R ≤ 1 := hRH.trans hRh1
  rcases stationary_coefficient_products (c := c) (R := R) ha hu hTp with ⟨hInput, hTotal⟩
  constructor
  · rw [hInput]
    have hNum : c0 * (1 - Rh) ≤ c * (1 - R) :=
      mul_le_mul hc (sub_le_sub_left hRH 1) (sub_nonneg.mpr hRh1) hcPos
    have hNum0 : 0 ≤ c * (1 - R) := mul_nonneg hcPos (sub_nonneg.mpr hR1)
    exact (div_le_div_of_nonneg_right hNum hThp.le).trans
      (div_le_div_of_nonneg_left hNum0 hTp (add_le_add (le_refl (1 : ℝ)) hTH))
  · rw [hTotal]
    have hq := total_fraction_lower hTlo hTL hRL hR1
    have hm := mul_le_mul hc hq (div_nonneg hNumerator hTlp.le) hcPos
    convert hm using 1 <;> ring

end HlawkaSchatten.AboveExponent.Uniform
