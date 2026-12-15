module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicLogGapV4
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicRatioBounds

/-! Literal z in the cyclic reciprocal trial, on the full closed lower parameter half. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

noncomputable def cyclicZ (p t : ℝ) : ℝ :=
  ((2 - t) / 3) * ((3 : ℝ) ^ (1 / p) / cyclicA p t)

theorem log_three_halves_upper : Real.log (3 / 2 : ℝ) ≤ (203 / 500 : ℝ) := by
  have hp : (3 / 2 : ℝ) ≤ (2003171 / 2000000 : ℝ) ^ (256 : ℕ) := by norm_num
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2) hp
  rw [Real.log_pow] at hl
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2003171 / 2000000)
  norm_num at hl ht
  linarith only [hl, ht]

theorem three_halves_root_upper :
    (3 / 2 : ℝ) ^ (4 / 17 : ℝ) ≤ (1101 / 1000 : ℝ) := by
  have h := (Checks.RationalPower.natRat_rpow_le_iff
    (a := 3) (b := 2) (c := 1101) (d := 1000) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  exact h

theorem cyclicZ_pos {p t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 2) : 0 < cyclicZ p t := by
  unfold cyclicZ
  exact mul_pos (div_pos (sub_pos.mpr ht1) (by norm_num))
    (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (cyclicA_pos ht0))

theorem cyclicZ_upper {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    cyclicZ p t < (551 / 1000 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have ht : 0 ≤ t := by linarith
  have hbase : (0 : ℝ) < 2 + t ^ p := by positivity
  have he : (3 : ℝ) ^ (1 / p) / cyclicA p t = (3 / (2 + t ^ p)) ^ (1 / p) := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) hbase.le]
    simp only [cyclicA, add_comm]
  have hb : (3 : ℝ) / (2 + t ^ p) ≤ 3 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith only [Real.rpow_nonneg ht p] : (2 : ℝ) ≤ 2 + t ^ p)
  have hr := (Real.rpow_le_rpow (div_nonneg (by norm_num) hbase.le) hb
    (one_div_pos.mpr hp0).le).trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (show 1 / p ≤ (4 / 17 : ℝ) from (div_le_iff₀ hp0).mpr (by linarith))).trans
      three_halves_root_upper)
  rw [← he] at hr
  have hpre : (2 - t) / 3 ≤ (1 / 2 : ℝ) := by linarith
  have hpre0 : 0 ≤ (2 - t) / 3 := by linarith
  unfold cyclicZ
  calc
    _ ≤ (1 / 2 : ℝ) * (1101 / 1000 : ℝ) :=
      mul_le_mul hpre hr
        (div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (1 / p))
          (cyclicA_pos ht).le) (by norm_num)
    _ < (551 / 1000 : ℝ) := by norm_num

end HlawkaSchatten.AboveExponent.UpperRay
