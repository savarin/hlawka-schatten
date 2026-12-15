module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicReference
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicGrowthParameters
public import HlawkaSchatten.AboveExponent.UpperRay.PopoviciuAnchorsV2

/-! Original Q7 diagonal tangent lower bound, with actual reciprocal and reference directions. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Checks Set

theorem cyclic_a_rate_upper {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (3 : ℝ) ^ (-(1 / p)) ≤ (773 / 1000 : ℝ) *
      Real.exp ((63 / 1000 : ℝ) * (p - 17 / 4)) := by
  have hp0 : 0 < p := by linarith
  have ha := (RationalPower.natRat_rpow_le_iff
    (a := 1) (b := 3) (c := 773) (d := 1000) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at ha
  have ha0 : (3 : ℝ) ^ (-(4 / 17 : ℝ)) ≤ (773 / 1000 : ℝ) := by
    simpa only [Real.rpow_neg_eq_inv_rpow, show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num] using ha
  have hr : Real.log 3 / ((17 / 4 : ℝ) * p) ≤ (63 / 1000 : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (17 / 4 : ℝ) * p)).mpr
    nlinarith only [log_three_upper_for_cyclic_growth, hp]
  have he : (Real.log 3 / (17 / 4 : ℝ)) * (1 - (17 / 4 : ℝ) / p) =
      (Real.log 3 / ((17 / 4 : ℝ) * p)) * (p - 17 / 4) := by
    field_simp [hp0.ne'] <;> ring
  rw [cyclic_a_exponential_identity hp0, he]
  exact mul_le_mul ha0 (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hp))) (Real.exp_pos _).le
      (by norm_num : (0 : ℝ) ≤ 773 / 1000)

theorem cyclic_pair_power_rate {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (3 / 20 : ℝ) ^ (p - 1) ≤ (211 / 100000 : ℝ) * ((17 / 4 : ℝ) / p) *
      Real.exp (-(13 / 100 : ℝ) * (p - 17 / 4)) := by
  have hp0 : 0 < p := by linarith
  have hbase := (RationalPower.natRat_rpow_le_iff
    (a := 3) (b := 20) (c := 211) (d := 100000) (m := 13) (n := 4)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at hbase
  have hlog : Real.log (3 / 20 : ℝ) ≤ -(69 / 100 : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 20)
      (by norm_num : (3 / 20 : ℝ) ≤ 1 / 2)
    have he : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [← Real.log_inv]
      norm_num
    rw [he] at h
    linarith only [h, log_two_gt_069]
  let D : ℝ := p - 17 / 4
  let k : ℝ := Real.log (3 / 20 : ℝ) + 13 / 100
  have hD : 0 ≤ D := sub_nonneg.mpr hp
  have hk : k ≤ -(4 / 17 : ℝ) := by dsimp only [k]; linarith only [hlog]
  have ht := Real.add_one_le_exp (-k * D)
  have hpp : p / (17 / 4 : ℝ) ≤ Real.exp (-k * D) := by
    have hm := mul_le_mul_of_nonneg_right hk hD
    dsimp only [D] at ht hm
    linarith only [ht, hm]
  have hmul := mul_le_mul_of_nonneg_right hpp (Real.exp_pos (k * D)).le
  have hex : Real.exp (-k * D) * Real.exp (k * D) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  rw [hex] at hmul
  have he : Real.exp (k * D) ≤ (17 / 4 : ℝ) / p := by
    apply (le_div_iff₀ hp0).mpr
    nlinarith only [hmul]
  have hpower : (3 / 20 : ℝ) ^ D ≤ ((17 / 4 : ℝ) / p) * Real.exp (-(13 / 100 : ℝ) * D) := by
    have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(13 / 100 : ℝ) * D)).le
    have hid : Real.exp (k * D) * Real.exp (-(13 / 100 : ℝ) * D) = (3 / 20 : ℝ) ^ D := by
      rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 20)]
      congr 1
      dsimp only [k]
      ring
    rwa [hid] at hm
  have hsum : p - 1 = (13 / 4 : ℝ) + D := by dsimp only [D]; ring
  rw [hsum, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 20)]
  have hm := mul_le_mul hbase hpower (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20) D)
    (by norm_num : (0 : ℝ) ≤ 211 / 100000)
  simpa only [D, mul_assoc] using hm

theorem cyclic_diagonal_tangent_lower {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p) :
    (269 / 1000 : ℝ) * ((17 / 4 : ℝ) / p) * Real.exp (-(13 / 100 : ℝ) * (p - 17 / 4)) ≤
      (2 - 1 / cyclicConstant p) * (tau / cyclicA p tau) ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  let a : ℝ := (3 : ℝ) ^ (-(1 / p))
  let h : ℝ := (17 / 4 : ℝ) / p
  let E : ℝ := Real.exp (-(13 / 100 : ℝ) * (p - 17 / 4))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hh : 0 < h := by dsimp only [h]; positivity
  have hE : 0 < E := Real.exp_pos _
  have hapow : a ^ (p - 1) = 1 / (3 * a) := by
    have he : a ^ (p - 1) * a = (1 / 3 : ℝ) := by
      have heq : a ^ (p - 1) * a = a ^ (p - 1 + 1) := by
        calc
          a ^ (p - 1) * a = a ^ (p - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = a ^ (p - 1 + 1) := (Real.rpow_add ha _ _).symm
      rw [heq]
      dsimp only [a]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hmul : -(1 / p) * (p - 1 + 1) = (-1 : ℝ) := by field_simp [hp0.ne']; ring
      rw [hmul]
      norm_num
    apply (eq_div_iff (by positivity : (3 : ℝ) * a ≠ 0)).mpr
    nlinarith only [he]
  have haub := cyclic_a_rate_upper hp
  have hl := cyclic_reciprocal_lower_rate hp
  have hlambda : (317 / 500 : ℝ) / (3 * (773 / 1000 : ℝ)) * h * E ≤
      (1 / cyclicConstant p) * a ^ (p - 1) := by
    rw [hapow, mul_one_div]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * a)).mpr
    have hm := mul_le_mul_of_nonneg_left haub
      (by positivity : 0 ≤ (317 / 500 : ℝ) / (3 * (773 / 1000 : ℝ)) * h * E * 3)
    have he : E * Real.exp ((63 / 1000 : ℝ) * (p - 17 / 4)) =
        Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4)) := by
      dsimp only [E]
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (317 / 500 : ℝ) / (3 * (773 / 1000 : ℝ)) * h * E * 3 * a := by ring
      _ ≤ (317 / 500 : ℝ) / (3 * (773 / 1000 : ℝ)) * h * E * 3 *
          ((773 / 1000 : ℝ) * Real.exp ((63 / 1000 : ℝ) * (p - 17 / 4))) := hm
      _ = (317 / 500 : ℝ) * h *
          (E * Real.exp ((63 / 1000 : ℝ) * (p - 17 / 4))) := by ring
      _ = (317 / 500 : ℝ) * h * Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4)) := by rw [he]
      _ ≤ _ := hl
  have hpos := cyclic_upper_ray_reference_bounds hp ht hmax
  have hrC : 0 ≤ ((1 - tau) / 2) * (2 / cyclicB p tau) :=
    mul_nonneg hpos.2.2.1.le hpos.2.2.2.2.1.le
  have hrC2 : ((1 - tau) / 2) * (2 / cyclicB p tau) ≤ (3 / 20 : ℝ) := by
    nlinarith only [hpos.2.2.2.1, hpos.2.2.1.le, hpos.2.2.2.2.2]
  have hpairs := (Real.rpow_le_rpow hrC hrC2 (by linarith : 0 ≤ p - 1)).trans
    (cyclic_pair_power_rate hp)
  have hj := (cyclic_upper_ray_tangent_powers hp ht hmax).1
  have hai : 1 / (3 : ℝ) ^ (1 / p) = a := by
    dsimp only [a]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [one_div]
  rw [hai] at hj
  change (2 - 1 / cyclicConstant p) * (tau * (1 / cyclicA p tau)) ^ (p - 1) =
    (1 / cyclicConstant p) * a ^ (p - 1) -
      2 * (((1 - tau) / 2) * (2 / cyclicB p tau)) ^ (p - 1) at hj
  have hdiv : tau / cyclicA p tau = tau * (1 / cyclicA p tau) := by ring
  rw [hdiv]
  change (269 / 1000 : ℝ) * h * E ≤ _
  change _ ≤ (211 / 100000 : ℝ) * h * E at hpairs
  nlinarith only [hlambda, hpairs, hj, mul_pos hh hE]

end HlawkaSchatten.AboveExponent.UpperRay
