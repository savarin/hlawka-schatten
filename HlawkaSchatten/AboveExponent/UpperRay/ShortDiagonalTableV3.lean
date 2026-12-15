module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortDiagonalTransport

/-! Original full closed table: diagonal power bounds from explicit stationarity and geometry. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem short_pair_second_table_fixed (j : Fin 4) (hj : j ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (639 / 1000 : ℝ) *
      (max 0 (shortPairTableP j t - ((7 / 5 - shortPairTableP j t) / (87 / 100)) *
        shortPairTableD j t)) ^ (13 / 4 : ℝ) + 2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) <
      (1361 / 1000 : ℝ) * shortPairTableD j t ^ (13 / 4 : ℝ) := by
  fin_cases j
  · exact (hj rfl).elim
  · simpa [shortPairTableP, shortPairTableD, shortPairTableP0, shortPairTableP1,
      shortPairTableD0, shortPairTableD1] using original_short_second_diagonal_segment_23 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableP0, shortPairTableP1,
      shortPairTableD0, shortPairTableD1] using original_short_second_diagonal_segment_34 ht
  · simpa [shortPairTableP, shortPairTableD, shortPairTableP0, shortPairTableP1,
      shortPairTableD0, shortPairTableD1] using original_short_second_diagonal_segment_45 ht

theorem short_pair_second_table_D (j : Fin 4) (hj : j ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (517 / 1000 : ℝ) ≤ shortPairTableD j t := by
  fin_cases j
  · exact (hj rfl).elim
  all_goals norm_num [shortPairTableD, shortPairTableD0, shortPairTableD1]
  all_goals nlinarith only [ht.1]

theorem short_pair_diagonal_scale {p D : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hD : (517 / 1000 : ℝ) ≤ D) : (4 / 5 : ℝ) < D ^ (1 / p) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hDp : 0 < D := by linarith only [hD]
  apply (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (Real.rpow_nonneg hDp.le _) hp0).mp
  rw [← Real.rpow_mul hDp.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 4 / 5)
    (by norm_num : (4 / 5 : ℝ) ≤ 1) (show (4 : ℝ) ≤ p by linarith only [hp])
  norm_num at h
  linarith only [h, hD]

theorem short_pair_table_diagonal_power (j : Fin 4) {t p ni d w : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : (17 / 4 : ℝ) ≤ p)
    (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hni : ((7 / 5 - shortPairTableP j t) / (87 / 100) : ℝ) ≤ ni)
    (hgeometry : w ≤ shortPairTableP j t - ni * d)
    (htheta : d ≤ (119 / 100 : ℝ) * w)
    (hstationary : (1361 / 1000 : ℝ) * d ^ (p - 1) ≤
      (639 / 1000 : ℝ) * w ^ (p - 1) + 2 * (11 / 25 : ℝ) ^ (p - 1)) :
    d ^ p ≤ shortPairTableD j t ^ (17 / 4 : ℝ) := by
  let P := shortPairTableP j t
  let D := shortPairTableD j t
  let n := ((7 / 5 - P) / (87 / 100) : ℝ)
  have hrange := short_pair_table_ranges j ht
  have hDpos : 0 < D := by dsimp only [D]; linarith only [hrange.2.1.1]
  have hD1 : D ≤ 1 := by dsimp only [D]; linarith only [hrange.2.1.2]
  have hP1 : P ≤ (98 / 100 : ℝ) := hrange.1.2
  have hnonneg : 0 ≤ n := by dsimp only [n]; linarith only [hP1]
  have hwgeom : w ≤ P - n * d := by
    have h := mul_le_mul_of_nonneg_right hni hd
    change w ≤ P - n * d
    change w ≤ P - ni * d at hgeometry
    change n * d ≤ ni * d at h
    linarith only [hgeometry, h]
  by_cases hj : j = 0
  · subst j
    have hfit : P / (n + 100 / 119) ≤ D := by
      have h := original_short_first_diagonal_segment ht
      norm_num [P, D, n, shortPairTableP, shortPairTableD, shortPairTableP0,
        shortPairTableP1, shortPairTableD0, shortPairTableD1] at h ⊢
      exact h
    have hden : 0 < n + 100 / 119 := by linarith only [hnonneg]
    have hfit' := (div_le_iff₀ hden).mp hfit
    have hdD : d ≤ D := by
      apply (mul_le_mul_iff_right₀ hden).mp
      nlinarith only [hfit', hwgeom, htheta]
    exact (Real.rpow_le_rpow hd hdD (by linarith only [hp])).trans
      (Real.rpow_le_rpow_of_exponent_ge hDpos hD1 hp)
  · by_contra hnot
    have hbad : D ^ (17 / 4 : ℝ) < d ^ p := lt_of_not_ge hnot
    have hdD : D < d := by
      by_contra hnotD
      have hdD : d ≤ D := le_of_not_gt hnotD
      have h := (Real.rpow_le_rpow hd hdD (by linarith only [hp])).trans
        (Real.rpow_le_rpow_of_exponent_ge hDpos hD1 hp)
      exact (not_lt_of_ge h) hbad
    have hDfloor := short_pair_second_table_D j hj ht
    change (517 / 1000 : ℝ) ≤ D at hDfloor
    have hroot := short_pair_diagonal_scale hp hDfloor
    let W := max 0 (P - n * D)
    have hww : w ≤ W := by
      have hn := mul_le_mul_of_nonneg_left hdD.le hnonneg
      exact (show w ≤ P - n * D by linarith only [hwgeom, hn]).trans (le_max_right _ _)
    have hnlow : (42 / 87 : ℝ) ≤ n := by dsimp only [n]; linarith only [hP1]
    have hprod := mul_le_mul hnlow hDfloor (by norm_num : (0 : ℝ) ≤ 517 / 1000) hnonneg
    have hW8 : W < (4 / 5 : ℝ) := by
      apply max_lt_iff.mpr
      constructor
      · norm_num
      · linarith only [hP1, hprod]
    have hfixed := short_pair_second_table_fixed j hj ht
    change (639 / 1000 : ℝ) * W ^ (13 / 4 : ℝ) +
      2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * D ^ (13 / 4 : ℝ) at hfixed
    have hresult := short_diagonal_exponent_transport hp hDpos hw hd (le_max_left _ _) hww
      (hW8.le.trans hroot.le) (show (11 / 25 : ℝ) ≤ D ^ (1 / p) by linarith only [hroot])
      hfixed hstationary
    exact (not_lt_of_ge hresult) hbad

end HlawkaSchatten.AboveExponent.UpperRay
