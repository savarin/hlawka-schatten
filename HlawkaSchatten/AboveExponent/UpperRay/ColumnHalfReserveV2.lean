module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFixed

/-! Original .565 reserve with the exact z(.5) breakpoint, not a substituted rational cut. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem column_half_break_identity :
    1 - (57 / 100 : ℝ) * entryColumnBreak (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (4 / 17 : ℝ) := by
  unfold entryColumnBreak
  ring

theorem column_half_break_power :
    (1 - (57 / 100 : ℝ) * entryColumnBreak (1 / 2 : ℝ)) ^ (13 / 4 : ℝ) =
      (1 / 2 : ℝ) ^ (13 / 17 : ℝ) := by
  rw [column_half_break_identity, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  norm_num

theorem column_half_break_lt54 : entryColumnBreak (1 / 2 : ℝ) < (27 / 50 : ℝ) := by
  have hroot : (3461 / 5000 : ℝ) < (1 / 2 : ℝ) ^ (4 / 17 : ℝ) := by
    apply (Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 3461 / 5000)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)
      (by norm_num : (0 : ℝ) < 17)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_natCast]
  unfold entryColumnBreak
  linarith only [hroot]

theorem column565_endpoint0 {ell : ℝ} (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ)) :
    ell * (1 / 2 : ℝ) ^ (13 / 17 : ℝ) + (0 : ℝ) + (2 - ell) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  apply entry_theta_lambda_interpolate hell0 hell
  · have h := original_column_565_endpoint_0_0
    norm_num at h ⊢
    exact h
  · have h := original_column_565_endpoint_1_0
    norm_num at h ⊢
    exact h

theorem column565_endpoint1 {ell : ℝ} (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ)) :
    ell * (1 / 2 : ℝ) ^ (13 / 17 : ℝ) + entryColumnBreak (1 / 2 : ℝ) ^ (13 / 4 : ℝ) + (2 - ell) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  apply entry_theta_lambda_interpolate hell0 hell
  · have h := original_column_565_endpoint_0_1
    norm_num at h ⊢
    exact h
  · have h := original_column_565_endpoint_1_1
    norm_num at h ⊢
    exact h

theorem column565_endpoint2 {ell : ℝ} (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ)) :
    ell * (3461 / 5000 : ℝ) ^ (13 / 4 : ℝ) + (27 / 50 : ℝ) ^ (13 / 4 : ℝ) + (2 - ell) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  apply entry_theta_lambda_interpolate hell0 hell
  · have h := original_column_565_endpoint_0_2
    norm_num at h ⊢
    exact h
  · have h := original_column_565_endpoint_1_2
    norm_num at h ⊢
    exact h

theorem column_half_reserve {ell W z : ℝ} (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hz : z ∈ Icc (0 : ℝ) (27 / 50 : ℝ))
    (hcap : W ≤ (1 / 2 : ℝ) ^ (13 / 17 : ℝ))
    (hlinear : W ≤ (1 - (57 / 100 : ℝ) * z) ^ (13 / 4 : ℝ)) :
    ell * W + z ^ (13 / 4 : ℝ) + (2 - ell) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) <
      (133 / 200 : ℝ) := by
  let z0 := entryColumnBreak (1 / 2 : ℝ)
  have hz0 : 0 ≤ z0 := entry_column_break_nonneg (by norm_num)
  have hz054 : z0 < (27 / 50 : ℝ) := column_half_break_lt54
  by_cases hlow : z ≤ z0
  · have hzpow := Real.rpow_le_rpow hz.1 hlow (by norm_num : (0 : ℝ) ≤ 13 / 4)
    have hW := mul_le_mul_of_nonneg_left hcap hell0
    have hend := column565_endpoint1 hell0 hell
    change ell * (1 / 2 : ℝ) ^ (13 / 17 : ℝ) + z0 ^ (13 / 4 : ℝ) +
      (2 - ell) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) at hend
    linarith only [hzpow, hW, hend]
  · have hden : 0 < (27 / 50 : ℝ) - z0 := by linarith only [hz054]
    have ht : (z - z0) / ((27 / 50 : ℝ) - z0) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith only [hlow]) hden.le
      · apply (div_le_one hden).mpr
        linarith only [hz.2]
    have hx0 : 0 ≤ 1 - (57 / 100 : ℝ) * z0 := by
      rw [column_half_break_identity]
      positivity
    have hend0 : ell * (1 - (57 / 100 : ℝ) * z0) ^ (13 / 4 : ℝ) + z0 ^ (13 / 4 : ℝ) +
        (2 - ell) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
      rw [column_half_break_power]
      exact column565_endpoint1 hell0 hell
    have hseg := entry_two_power_segment (s := (13 / 4 : ℝ)) (a := ell) (b := (1 : ℝ))
      (c := (2 - ell) * (113 / 200 : ℝ) ^ (13 / 4 : ℝ)) (M := (133 / 200 : ℝ))
      (x0 := 1 - (57 / 100 : ℝ) * z0) (x1 := (3461 / 5000 : ℝ))
      (y0 := z0) (y1 := (27 / 50 : ℝ))
      (by norm_num) hell0 (by norm_num) hx0 (by norm_num) hz0 (by norm_num)
      (by simpa only [one_mul] using hend0)
      (by simpa only [one_mul] using column565_endpoint2 hell0 hell) ht
    have hdenN : (27 : ℝ) - z0 * 50 ≠ 0 := by linarith only [hden]
    have hex : (1 - (57 / 100 : ℝ) * z0) +
        (3461 / 5000 - (1 - (57 / 100 : ℝ) * z0)) * ((z - z0) / (27 / 50 - z0)) =
        1 - (57 / 100 : ℝ) * z := by field_simp [hden.ne', hdenN] <;> ring
    have hey : z0 + ((27 / 50 : ℝ) - z0) * ((z - z0) / (27 / 50 - z0)) = z := by
      field_simp [hden.ne', hdenN] <;> ring
    rw [hex, hey, one_mul] at hseg
    have hW := mul_le_mul_of_nonneg_left hlinear hell0
    linarith only [hseg, hW]

theorem column_small_mass_input {p ell w z u c : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hw : 0 ≤ w) (hwMass : w ^ p ≤ (1 / 2 : ℝ))
    (hz : z ∈ Icc (0 : ℝ) (27 / 50 : ℝ)) (hwcap : w ≤ 1 - (57 / 100 : ℝ) * z)
    (hu : 0 ≤ u) (hc : (133 / 200 : ℝ) ≤ c)
    (hrow : (2 - ell) * u ^ (p - 1) + ell * w ^ (p - 1) + z ^ (p - 1) = c) :
    (113 / 200 : ℝ) < u := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs0 : 0 ≤ p - 1 := by linarith only [hp]
  have hsexp : (13 / 4 : ℝ) ≤ p - 1 := by linarith only [hp]
  have hcap0 := Real.rpow_le_rpow (Real.rpow_nonneg hw p) hwMass (div_nonneg hs0 hp0.le)
  rw [← Real.rpow_mul hw] at hcap0
  have hemul : p * ((p - 1) / p) = p - 1 := by field_simp [hp0.ne']
  rw [hemul] at hcap0
  have hratio : (13 / 17 : ℝ) ≤ (p - 1) / p := by
    apply (le_div_iff₀ hp0).mpr
    linarith only [hp]
  have hcap1 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hratio
  have hWlin0 : 0 ≤ 1 - (57 / 100 : ℝ) * z := hw.trans hwcap
  have hWlin1 : 1 - (57 / 100 : ℝ) * z ≤ 1 := by nlinarith only [hz.1]
  have hlin0 := Real.rpow_le_rpow hw hwcap hs0
  have hlin1 := Real.rpow_le_rpow_of_exponent_ge' hWlin0 hWlin1 (by norm_num : (0 : ℝ) ≤ 13 / 4) hsexp
  have hres := column_half_reserve hell0 hell hz (hcap0.trans hcap1) (hlin0.trans hlin1)
  have hz1 : z ≤ 1 := by linarith only [hz.2]
  have hzpow := Real.rpow_le_rpow_of_exponent_ge' hz.1 hz1 (by norm_num : (0 : ℝ) ≤ 13 / 4) hsexp
  by_contra hnot
  have hup := Real.rpow_le_rpow hu (le_of_not_gt hnot) hs0
  have hufixed := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 113 / 200)
    (by norm_num : (113 / 200 : ℝ) ≤ 1) hsexp
  have hm := mul_le_mul_of_nonneg_left (hup.trans hufixed)
    (show 0 ≤ 2 - ell by linarith only [hell])
  linarith only [hres, hzpow, hm, hrow, hc]

end HlawkaSchatten.AboveExponent.UpperRay
