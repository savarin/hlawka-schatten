module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryPowerSegments
public import HlawkaSchatten.AboveExponent.UpperRay.EntryThetaFixedV2

/-! Original .58 remaining input reserve, whole z range and every exponent s>=13/4. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem entry_theta_other_endpoint0 {ell : ℝ} (hell0 : 0 ≤ ell)
    (hell : ell ≤ (639 / 1000 : ℝ)) :
    ell * (0 : ℝ) ^ (13 / 4 : ℝ) + (0 : ℝ) ^ (13 / 4 : ℝ) +
      (2 - ell) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  apply entry_theta_lambda_interpolate hell0 hell
  · have h := original_entry_theta_other_input_0_0
    norm_num at h ⊢
    exact h
  · have h := original_entry_theta_other_input_1_0
    norm_num at h ⊢
    exact h

theorem entry_theta_other_endpoint1 {ell : ℝ} (hell0 : 0 ≤ ell)
    (hell : ell ≤ (639 / 1000 : ℝ)) :
    ell * (35/54 : ℝ) ^ (13 / 4 : ℝ) + (50/81 : ℝ) ^ (13 / 4 : ℝ) +
      (2 - ell) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  apply entry_theta_lambda_interpolate hell0 hell
  · have h := original_entry_theta_other_input_0_1
    norm_num at h ⊢
    exact h
  · have h := original_entry_theta_other_input_1_1
    norm_num at h ⊢
    exact h

theorem entry_theta_other_endpoint2 {ell : ℝ} (hell0 : 0 ≤ ell)
    (hell : ell ≤ (639 / 1000 : ℝ)) :
    ell * (6067/10000 : ℝ) ^ (13 / 4 : ℝ) + (69/100 : ℝ) ^ (13 / 4 : ℝ) +
      (2 - ell) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  apply entry_theta_lambda_interpolate hell0 hell
  · have h := original_entry_theta_other_input_0_2
    norm_num at h ⊢
    exact h
  · have h := original_entry_theta_other_input_1_2
    norm_num at h ⊢
    exact h

theorem entry_theta_other_input_fixed_reserve {ell w z : ℝ}
    (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hz : z ∈ Icc (0 : ℝ) (69 / 100 : ℝ)) (hw : 0 ≤ w)
    (hsmall : w ≤ (21 / 20 : ℝ) * z) (hlarge : w ≤ 1 - (57 / 100 : ℝ) * z) :
    ell * w ^ (13 / 4 : ℝ) + z ^ (13 / 4 : ℝ) +
      (2 - ell) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ) < (133 / 200 : ℝ) := by
  by_cases hlow : z ≤ (50 / 81 : ℝ)
  · have ht : z / (50 / 81 : ℝ) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg hz.1 (by norm_num)
      · exact (div_le_one (by norm_num : (0 : ℝ) < 50 / 81)).mpr hlow
    have hseg := entry_two_power_segment (s := (13 / 4 : ℝ)) (a := ell) (b := (1 : ℝ))
      (c := (2 - ell) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ)) (M := (133 / 200 : ℝ))
      (x0 := (0 : ℝ)) (x1 := (35 / 54 : ℝ)) (y0 := (0 : ℝ)) (y1 := (50 / 81 : ℝ))
      (by norm_num) hell0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [one_mul] using entry_theta_other_endpoint0 hell0 hell)
      (by simpa only [one_mul] using entry_theta_other_endpoint1 hell0 hell) ht
    have hex : (0 : ℝ) + (35 / 54 - 0) * (z / (50 / 81)) = (21 / 20 : ℝ) * z := by ring
    have hey : (0 : ℝ) + (50 / 81 - 0) * (z / (50 / 81)) = z := by ring
    rw [hex, hey, one_mul] at hseg
    have hm := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hw hsmall (by norm_num : (0 : ℝ) ≤ 13 / 4)) hell0
    linarith only [hseg, hm]
  · have ht : (z - (50 / 81 : ℝ)) / ((69 / 100 : ℝ) - 50 / 81) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith only [hlow]) (by norm_num)
      · apply (div_le_one (by norm_num : (0 : ℝ) < 69 / 100 - 50 / 81)).mpr
        linarith only [hz.2]
    have hseg := entry_two_power_segment (s := (13 / 4 : ℝ)) (a := ell) (b := (1 : ℝ))
      (c := (2 - ell) * (29 / 50 : ℝ) ^ (13 / 4 : ℝ)) (M := (133 / 200 : ℝ))
      (x0 := (35 / 54 : ℝ)) (x1 := (6067 / 10000 : ℝ))
      (y0 := (50 / 81 : ℝ)) (y1 := (69 / 100 : ℝ))
      (by norm_num) hell0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa only [one_mul] using entry_theta_other_endpoint1 hell0 hell)
      (by simpa only [one_mul] using entry_theta_other_endpoint2 hell0 hell) ht
    have hex : (35 / 54 : ℝ) + (6067 / 10000 - 35 / 54) *
        ((z - 50 / 81) / (69 / 100 - 50 / 81)) = 1 - (57 / 100 : ℝ) * z := by ring
    have hey : (50 / 81 : ℝ) + (69 / 100 - 50 / 81) *
        ((z - 50 / 81) / (69 / 100 - 50 / 81)) = z := by ring
    rw [hex, hey, one_mul] at hseg
    have hm := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hw hlarge (by norm_num : (0 : ℝ) ≤ 13 / 4)) hell0
    linarith only [hseg, hm]

theorem entry_theta_other_input_reserve {s ell w z : ℝ}
    (hs : (13 / 4 : ℝ) ≤ s) (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hz : z ∈ Icc (0 : ℝ) (69 / 100 : ℝ)) (hw : 0 ≤ w)
    (hsmall : w ≤ (21 / 20 : ℝ) * z) (hlarge : w ≤ 1 - (57 / 100 : ℝ) * z) :
    ell * w ^ s + z ^ s + (2 - ell) * (29 / 50 : ℝ) ^ s < (133 / 200 : ℝ) := by
  have hbase := entry_theta_other_input_fixed_reserve hell0 hell hz hw hsmall hlarge
  have hw1 : w ≤ 1 := by nlinarith only [hlarge, hz.1]
  have hz1 : z ≤ 1 := by linarith only [hz.2]
  have hwR := Real.rpow_le_rpow_of_exponent_ge' hw hw1 (by norm_num : (0 : ℝ) ≤ 13 / 4) hs
  have hzR := Real.rpow_le_rpow_of_exponent_ge' hz.1 hz1 (by norm_num : (0 : ℝ) ≤ 13 / 4) hs
  have hcR := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 29 / 50)
    (by norm_num : (29 / 50 : ℝ) ≤ 1) hs
  have hm0 := mul_le_mul_of_nonneg_left hwR hell0
  have hm1 := mul_le_mul_of_nonneg_left hcR (show 0 ≤ 2 - ell by linarith only [hell])
  linarith only [hbase, hm0, hzR, hm1]

theorem entry_theta_remaining_input {s ell w z u c : ℝ}
    (hs : (13 / 4 : ℝ) ≤ s) (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hz : z ∈ Icc (0 : ℝ) (69 / 100 : ℝ)) (hw : 0 ≤ w)
    (hsmall : w ≤ (21 / 20 : ℝ) * z) (hlarge : w ≤ 1 - (57 / 100 : ℝ) * z)
    (hu : 0 ≤ u) (hc : (133 / 200 : ℝ) ≤ c)
    (hrow : (2 - ell) * u ^ s + ell * w ^ s + z ^ s = c) : (29 / 50 : ℝ) < u := by
  have hres := entry_theta_other_input_reserve hs hell0 hell hz hw hsmall hlarge
  by_contra hnot
  have hup := Real.rpow_le_rpow hu (le_of_not_gt hnot) (show 0 ≤ s by linarith only [hs])
  have hm := mul_le_mul_of_nonneg_left hup (show 0 ≤ 2 - ell by linarith only [hell])
  linarith only [hres, hm, hrow, hc]

end HlawkaSchatten.AboveExponent.UpperRay
