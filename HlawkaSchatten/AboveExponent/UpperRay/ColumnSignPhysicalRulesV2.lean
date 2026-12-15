module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnSignRatio
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnGradientBounds
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnMassPowerGeometry

/-! Original final-sign scalar consequences of actual row and pair identities, all signed cases retained. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten Set

theorem column_negative_cap_gradient {p B : ℝ} (hp : 1 < p) :
    0 ≤ powerGradient p B + (max 0 (-B)) ^ (p - 1) := by
  by_cases hB : 0 ≤ B
  · rw [max_eq_left (by linarith only [hB] : -B ≤ 0),
      Real.zero_rpow (by linarith only [hp] : p - 1 ≠ 0), add_zero]
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg B) _) hB
  · have hneg : B < 0 := lt_of_not_ge hB
    rw [max_eq_right (by linarith only [hneg] : 0 ≤ -B)]
    have hg : powerGradient p B = -(-B) ^ (p - 1) := by
      rw [powerGradient_eq_signedPower]
      simp only [signedPower, sign_neg hneg, SignType.coe_neg, SignType.coe_one,
        neg_mul, one_mul, abs_of_neg hneg]
    rw [hg]
    linarith only []

theorem column_negative_cap_bounds {B g : ℝ} (hg : 0 ≤ g) (hB : -g ≤ B) :
    max 0 (-B) ∈ Icc (0 : ℝ) g := by
  exact ⟨le_max_left _ _, max_le hg (by linarith only [hB])⟩

theorem column_final_sign_input075 {p A w u c B t : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hA : 0 < A)
    (hroot : A ^ (1 / (p - 1)) ≤ (39 / 25 : ℝ) ^ (4 / 13 : ℝ))
    (hw : 0 < w) (hmass : w ^ p ≤ 1) (hu : 0 ≤ u) (ht : t ≤ 0)
    (hB : B ≤ (69 / 100 : ℝ))
    (hglobal : 1 - (91 / 100 : ℝ) * oldColumnMass (357 / 500 : ℝ)
      (11 / 25 : ℝ) (w ^ p) ≤ c)
    (hactual : A * powerGradient p u = c - powerGradient p B - t) :
    (3 / 4 : ℝ) * w < u := by
  have hs : (13 / 4 : ℝ) ≤ p - 1 := by linarith only [hp]
  have hs0 : 0 < p - 1 := by linarith only [hp]
  have hgrad : powerGradient p B ≤ (69 / 100 : ℝ) ^ (p - 1) := by
    have hm : powerGradient p B ≤ powerGradient p (69 / 100 : ℝ) := by
      rw [powerGradient_eq_signedPower, powerGradient_eq_signedPower]
      exact (strictMono_signedPower hs0).monotone hB
    rwa [column_gradient_nonneg_eq (by linarith only [hp])
      (by norm_num : (0 : ℝ) ≤ 69 / 100)] at hm
  have hfixed := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 69 / 100) (by norm_num : (69 / 100 : ℝ) ≤ 1) hs
  have hW := column_member_power_mass_bound hp hw.le hmass
  have hWscale := mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 16 / 25)
  have hbudget := column_final_sign_mass_budget
    (show w ^ p ∈ Icc (0 : ℝ) 1 from ⟨Real.rpow_nonneg hw.le _, hmass⟩)
  rw [column_gradient_nonneg_eq (by linarith only [hp]) hu] at hactual
  have hlower : (16 / 25 : ℝ) * w ^ (p - 1) < A * u ^ (p - 1) := by
    linarith only [hgrad, hfixed, hWscale, hbudget, hglobal, hactual, ht]
  by_contra hn
  have hpow := Real.rpow_le_rpow hu (le_of_not_gt hn) hs0.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4) hw.le] at hpow
  have hup := mul_le_mul_of_nonneg_left hpow hA.le
  have hcost := column_final_sign_power_cost hs hA hroot
  have hcostW := mul_lt_mul_of_pos_right hcost (Real.rpow_pos_of_pos hw (p - 1))
  nlinarith only [hlower, hup, hcostW]

theorem column_final_sign_pair_ratio {n P u w v zeta : ℝ}
    (hn : n ∈ Icc (21 / 100 : ℝ) 1) (hz : 0 ≤ zeta) (hP : 0 < P)
    (hw : 0 ≤ w) (hu : (3 / 4 : ℝ) * w ≤ u)
    (hlinear : (7 / 5 : ℝ) - (87 / 100 : ℝ) * n + (3 / 20 : ℝ) * zeta ≤ P)
    (hactual : P * v = w - n * u) : v ≤ columnSignRatio zeta * w := by
  let D : ℝ := (12173 / 10000 : ℝ) + (3 / 20 : ℝ) * zeta
  have hD : 0 < D := by dsimp only [D]; linarith only [hz]
  have hR := column_sign_ratio_bounds hz
  have hgap : 0 ≤ (n - (21 / 100 : ℝ)) *
      ((9 / 50 : ℝ) + (9 / 80 : ℝ) * zeta) :=
    mul_nonneg (sub_nonneg.mpr hn.1) (by linarith only [hz])
  have hpay : 1 - (3 / 4 : ℝ) * n ≤ columnSignRatio zeta *
      ((7 / 5 : ℝ) - (87 / 100 : ℝ) * n + (3 / 20 : ℝ) * zeta) := by
    change 1 - (3 / 4 : ℝ) * n ≤ ((337 / 400 : ℝ) / D) * _
    have h := (le_div_iff₀ hD).mpr
      (show (1 - (3 / 4 : ℝ) * n) * D ≤ (337 / 400 : ℝ) *
        ((7 / 5 : ℝ) - (87 / 100 : ℝ) * n + (3 / 20 : ℝ) * zeta) by
        dsimp only [D]; nlinarith only [hgap])
    convert! h using 1 <;> ring
  have hPscale := mul_le_mul_of_nonneg_left hlinear hR.1.le
  have hWscale := mul_le_mul_of_nonneg_right (hpay.trans hPscale) hw
  have hNu := mul_le_mul_of_nonneg_left hu (show 0 ≤ n by linarith only [hn.1])
  apply (mul_le_mul_iff_left₀ hP).mp
  nlinarith only [hactual, hWscale, hNu]

theorem column_final_sign_gradient_bound {p B w zeta : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hz : 0 ≤ zeta) (hw : 0 ≤ w)
    (hB : B ≤ columnSignRatio zeta * w) :
    powerGradient p B ≤ columnSignRatio zeta ^ (p - 1) * w ^ (p - 1) := by
  have hR := column_sign_ratio_bounds hz
  have hm : powerGradient p B ≤ powerGradient p (columnSignRatio zeta * w) := by
    rw [powerGradient_eq_signedPower, powerGradient_eq_signedPower]
    exact (strictMono_signedPower (by linarith only [hp] : 0 < p - 1)).monotone hB
  rw [column_gradient_nonneg_eq (by linarith only [hp]) (mul_nonneg hR.1.le hw),
    Real.mul_rpow hR.1.le hw] at hm
  exact hm

end HlawkaSchatten.AboveExponent.UpperRay
