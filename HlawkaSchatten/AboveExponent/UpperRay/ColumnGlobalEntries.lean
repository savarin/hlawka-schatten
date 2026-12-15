module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnWholeBudget
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnMassPowerGeometry

/-! Original global .565 and .625-root input bounds, actual same-column powers retained for every exponent. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem column_global_input565 {p ell w z u c : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hw : 0 ≤ w) (hmass : w ^ p ≤ 1) (hz : z ∈ Icc (0 : ℝ) (27 / 50 : ℝ))
    (hgeometry : w + (57 / 100 : ℝ) * z ≤ 1) (hu : 0 ≤ u) (hc : (133 / 200 : ℝ) ≤ c)
    (hglobal : 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (27 / 50 : ℝ) (w ^ p) ≤ c)
    (hrow : (2 - ell) * u ^ (p - 1) + ell * w ^ (p - 1) + z ^ (p - 1) = c) :
    (113 / 200 : ℝ) < u := by
  by_cases hsmall : w ^ p ≤ (1 / 2 : ℝ)
  · exact column_small_mass_input hp hell0 hell hw hsmall hz
      (by linarith only [hgeometry]) hu hc hrow
  · have hX : w ^ p ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hsmall], hmass⟩
    have hbudget := column565_high_budget hell0 hell hX
    have hwpow := column_member_power_mass_bound hp hw hmass
    have hzpow := column_negative_loss_mass_bound hp (by norm_num : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1)
      hw hX.1 hz.1 hgeometry
    have hmW := mul_le_mul_of_nonneg_left hwpow hell0
    by_contra hnot
    have hup := Real.rpow_le_rpow hu (le_of_not_gt hnot) (show 0 ≤ p - 1 by linarith only [hp])
    have hufixed := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 113 / 200)
      (by norm_num : (113 / 200 : ℝ) ≤ 1) (show (13 / 4 : ℝ) ≤ p - 1 by linarith only [hp])
    have hmU := mul_le_mul_of_nonneg_left (hup.trans hufixed)
      (show 0 ≤ 2 - ell by linarith only [hell])
    linarith only [hrow, hbudget, hmW, hzpow, hmU, hglobal]

theorem column_global_input625 {p ell w z u c : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hw : 0 ≤ w) (hmass : w ^ p ≤ 1) (hz : z ∈ Icc (0 : ℝ) (56 / 125 : ℝ))
    (hgeometry : w + (57 / 100 : ℝ) * z ≤ 1) (hu : 0 ≤ u)
    (hglobal : 1 - (91 / 100 : ℝ) * oldColumnMass (153 / 200 : ℝ) (56 / 125 : ℝ) (w ^ p) ≤ c)
    (hrow : (2 - ell) * u ^ (p - 1) + ell * w ^ (p - 1) + z ^ (p - 1) = c) :
    (5 / 8 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) < u := by
  have hs0 : 0 < p - 1 := by linarith only [hp]
  have hwpow := column_member_power_mass_bound hp hw hmass
  have hmW := mul_le_mul_of_nonneg_left hwpow hell0
  have hpow : (5 / 8 : ℝ) ^ (13 / 4 : ℝ) < u ^ (p - 1) := by
    by_contra hnot
    have hup : u ^ (p - 1) ≤ (5 / 8 : ℝ) ^ (13 / 4 : ℝ) := le_of_not_gt hnot
    have hmU := mul_le_mul_of_nonneg_left hup (show 0 ≤ 2 - ell by linarith only [hell])
    by_cases hlow : w ^ p ≤ (7 / 10 : ℝ)
    · have hX : w ^ p ∈ Icc (0 : ℝ) (7 / 10 : ℝ) := ⟨Real.rpow_nonneg hw p, hlow⟩
      have hbudget := column625_low_budget hell0 hell hX
      have hz0 := Real.rpow_le_rpow hz.1 hz.2 hs0.le
      have hz1 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 56 / 125)
        (by norm_num : (56 / 125 : ℝ) ≤ 1) (show (13 / 4 : ℝ) ≤ p - 1 by linarith only [hp])
      have hzpow := hz0.trans hz1
      linarith only [hrow, hbudget, hmW, hzpow, hmU, hglobal]
    · have hX : w ^ p ∈ Icc (7 / 10 : ℝ) 1 := ⟨by linarith only [hlow], hmass⟩
      have hbudget := column625_high_budget hell0 hell hX
      have hzpow := column_negative_loss_mass_bound hp (by norm_num : (7 / 10 : ℝ) ∈ Icc (1 / 2 : ℝ) 1)
        hw hX.1 hz.1 hgeometry
      linarith only [hrow, hbudget, hmW, hzpow, hmU, hglobal]
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 8) _) hu hs0).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 8), div_mul_cancel₀ _ hs0.ne']
  exact hpow

end HlawkaSchatten.AboveExponent.UpperRay
