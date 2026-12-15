module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryNormSegmentsV2
public import HlawkaSchatten.AboveExponent.UpperRay.EntryThetaFixedV2

/-! Whole closed original terminal z segment, retaining both exact mass faces. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem entry_theta_terminal_face0 {z : ℝ} (hz : z ∈ Icc (57 / 100 : ℝ) (69 / 100 : ℝ)) :
    (639 / 1000 : ℝ) * (1 - (18 / 25 : ℝ) * z) ^ (13 / 4 : ℝ) + 2 * z ^ (13 / 4 : ℝ) <
      (1361 / 1000 : ℝ) * ((257/250 : ℝ) * z + 609/5000) ^ (13 / 4 : ℝ) := by
  have ht : (z - (57 / 100 : ℝ)) / (3 / 25 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> norm_num <;> linarith only [hz.1, hz.2]
  have hseg := entry_two_power_root_segment (s := (13 / 4 : ℝ))
    (a := (639 / 1000 : ℝ)) (b := (2 : ℝ)) (c := (1361 / 1000 : ℝ))
    (x0 := (737 / 1250 : ℝ)) (x1 := (629 / 1250 : ℝ))
    (y0 := (57 / 100 : ℝ)) (y1 := (69 / 100 : ℝ))
    (D0 := (8847/12500 : ℝ)) (D1 := (10389/12500 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    original_entry_theta_terminal_0_0 original_entry_theta_terminal_0_1 ht
  have hex : (737 / 1250 : ℝ) + (629 / 1250 - 737 / 1250) *
      ((z - 57 / 100) / (3 / 25)) = 1 - (18 / 25 : ℝ) * z := by ring
  have hey : (57 / 100 : ℝ) + (69 / 100 - 57 / 100) *
      ((z - 57 / 100) / (3 / 25)) = z := by ring
  have heD : (8847/12500 : ℝ) + (10389/12500 - 8847/12500) *
      ((z - 57 / 100) / (3 / 25)) = (257/250 : ℝ) * z + 609/5000 := by ring
  rw [hex, hey, heD] at hseg
  exact hseg

theorem entry_theta_terminal_face1 {z : ℝ} (hz : z ∈ Icc (57 / 100 : ℝ) (69 / 100 : ℝ)) :
    (639 / 1000 : ℝ) * (1 - (18 / 25 : ℝ) * z) ^ (13 / 4 : ℝ) + 2 * z ^ (13 / 4 : ℝ) <
      (1361 / 1000 : ℝ) * ((24/25 : ℝ) * z + 4031/25000) ^ (13 / 4 : ℝ) := by
  have ht : (z - (57 / 100 : ℝ)) / (3 / 25 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> norm_num <;> linarith only [hz.1, hz.2]
  have hseg := entry_two_power_root_segment (s := (13 / 4 : ℝ))
    (a := (639 / 1000 : ℝ)) (b := (2 : ℝ)) (c := (1361 / 1000 : ℝ))
    (x0 := (737 / 1250 : ℝ)) (x1 := (629 / 1250 : ℝ))
    (y0 := (57 / 100 : ℝ)) (y1 := (69 / 100 : ℝ))
    (D0 := (17711/25000 : ℝ)) (D1 := (20591/25000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    original_entry_theta_terminal_1_0 original_entry_theta_terminal_1_1 ht
  have hex : (737 / 1250 : ℝ) + (629 / 1250 - 737 / 1250) *
      ((z - 57 / 100) / (3 / 25)) = 1 - (18 / 25 : ℝ) * z := by ring
  have hey : (57 / 100 : ℝ) + (69 / 100 - 57 / 100) *
      ((z - 57 / 100) / (3 / 25)) = z := by ring
  have heD : (17711/25000 : ℝ) + (20591/25000 - 17711/25000) *
      ((z - 57 / 100) / (3 / 25)) = (24/25 : ℝ) * z + 4031/25000 := by ring
  rw [hex, hey, heD] at hseg
  exact hseg

theorem entry_theta_terminal_fixed {z : ℝ} (hz : z ∈ Icc (57 / 100 : ℝ) (69 / 100 : ℝ)) :
    (639 / 1000 : ℝ) * (1 - (18 / 25 : ℝ) * z) ^ (13 / 4 : ℝ) + 2 * z ^ (13 / 4 : ℝ) <
      (1361 / 1000 : ℝ) *
        (min ((257 / 250 : ℝ) * z + 609 / 5000)
          ((24 / 25 : ℝ) * z + 4031 / 25000)) ^ (13 / 4 : ℝ) := by
  by_cases h : (257 / 250 : ℝ) * z + 609 / 5000 ≤ (24 / 25 : ℝ) * z + 4031 / 25000
  · rw [min_eq_left h]
    exact entry_theta_terminal_face0 hz
  · rw [min_eq_right (le_of_not_ge h)]
    exact entry_theta_terminal_face1 hz

end HlawkaSchatten.AboveExponent.UpperRay
