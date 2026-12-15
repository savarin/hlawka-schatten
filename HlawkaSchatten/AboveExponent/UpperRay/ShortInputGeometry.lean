module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortDiagonalTableV3

/-! Actual unit mass and secant geometry in the unchanged original closed table. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem short_pair_table_input_lower (j : Fin 4) {t p u v d : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : (17 / 4 : ℝ) ≤ p) (hu : 0 ≤ u)
    (hunit : u ^ p + v ^ p + d ^ p = 1)
    (hv : v ^ p < (669 / 1000 : ℝ))
    (hd : d ^ p ≤ shortPairTableD j t ^ (17 / 4 : ℝ)) : shortPairTableU j t ≤ u := by
  have hrange := short_pair_table_ranges j ht
  have hU : 0 < shortPairTableU j t := by linarith only [hrange.2.2.1.1]
  have hU1 : shortPairTableU j t ≤ 1 := by linarith only [hrange.2.2.1.2]
  have hreserve := short_pair_table_unit j ht
  have hmass : shortPairTableU j t ^ (17 / 4 : ℝ) ≤ u ^ p := by
    linarith only [hunit, hv, hd, hreserve]
  have hpow := (Real.rpow_le_rpow_of_exponent_ge hU hU1 hp).trans hmass
  exact (Real.rpow_le_rpow_iff hU.le hu (by linarith only [hp])).mp hpow

theorem short_pair_table_actual_secant (j : Fin 4) {t ni u w v : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hni : ((7 / 5 - shortPairTableP j t) / (87 / 100) : ℝ) ≤ ni)
    (hu : shortPairTableU j t ≤ u) (hw : w ∈ Icc (0 : ℝ) 1)
    (hactual : shortPairTableP j t * v = w - ni * u) : v ≤ shortPairTableR j t * w := by
  have hrange := short_pair_table_ranges j ht
  have hP : 0 < shortPairTableP j t := by linarith only [hrange.1.1]
  have hU : 0 ≤ shortPairTableU j t := by linarith only [hrange.2.2.1.1]
  have hn : 0 ≤ ((7 / 5 - shortPairTableP j t) / (87 / 100) : ℝ) := by
    linarith only [hrange.1.2]
  have hni0 : 0 ≤ ni := hn.trans hni
  have hUw := mul_le_mul_of_nonneg_right hw.2 hU
  have hwu : w * shortPairTableU j t ≤ u := by linarith only [hUw, hu]
  have hprod := mul_le_mul_of_nonneg_left hwu hni0
  have hnU := mul_le_mul_of_nonneg_right hni hU
  have hsec := short_pair_table_secant j ht
  have hsum : 1 ≤ shortPairTableR j t * shortPairTableP j t + ni * shortPairTableU j t := by
    linarith only [hsec, hnU]
  have hsumw := mul_le_mul_of_nonneg_right hsum hw.1
  apply (mul_le_mul_iff_left₀ hP).mp
  nlinarith only [hactual, hprod, hsumw]

end HlawkaSchatten.AboveExponent.UpperRay
