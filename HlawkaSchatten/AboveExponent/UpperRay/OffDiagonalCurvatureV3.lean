module

public import HlawkaSchatten.AboveExponent.UpperRay.OffDiagonalValue
public import HlawkaSchatten.AboveExponent.UpperRay.PowerRemainderLowerV2

/-! Q7 off-diagonal member curvature, retaining the actual Q5 entry lower bound explicitly. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Set Calculus

theorem cyclic_u_ge_a_upper_ray {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p) :
    (3 : ℝ) ^ (-(1 / p)) ≤ 1 / cyclicA p tau := by
  have hp0 : 0 < p := by linarith
  have hi := cyclic_maximizer_interval hp ht hmax
  have ht0 : 0 ≤ tau := by linarith [hi.1]
  have htp : tau ^ p ≤ (1 : ℝ) ^ p := Real.rpow_le_rpow ht0 hi.2.le hp0.le
  have hA : cyclicA p tau ≤ (3 : ℝ) ^ (1 / p) := by
    apply (Real.rpow_le_rpow_iff (cyclicA_pos ht0).le (by positivity) hp0).mp
    rw [cyclicA_rpow hp0 ht0, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    simp only [Real.one_rpow] at htp
    linarith only [htp]
  have hm := one_div_le_one_div_of_le (cyclicA_pos ht0) hA
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  simpa only [one_div] using hm

theorem member_power_geometric_lower {p x y : ℝ} (hp : 3 ≤ p) (hx : 0 ≤ x) (hy : 0 < y) :
    (p - 1) / 2 * (x * y ^ 2) ^ ((p - 2) / 3) ≤ powerRemainder p x y := by
  let m : ℝ := (x + 2 * y) / 3
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hcube : x * y ^ 2 ≤ m ^ 3 := by
    have h := mul_nonneg (sq_nonneg (x - y)) (by linarith : 0 ≤ x + 8 * y)
    dsimp only [m]
    nlinarith only [h]
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ x * y ^ 2) hcube
    (by linarith : 0 ≤ (p - 2) / 3)
  have he : (m ^ 3) ^ ((p - 2) / 3) = m ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    congr 1
    ring
  rw [he] at hpow
  exact (mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ (p - 1) / 2)).trans
    (powerRemainder_weighted_lower hp hx hy)

theorem member_off_diagonal_curvature {p tau x : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p)
    (hx : (5 / 8 : ℝ) ^ (13 / (4 * (p - 1))) ≤ x) :
    (21 / 20 : ℝ) < (2 - 1 / cyclicConstant p) *
      powerRemainder p x (1 / cyclicA p tau) := by
  let a : ℝ := (3 : ℝ) ^ (-(1 / p))
  let u : ℝ := 1 / cyclicA p tau
  let b : ℝ := (5 / 8 : ℝ) ^ (13 / (4 * (p - 1)))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have hau : a ≤ u := cyclic_u_ge_a_upper_ray hp ht hmax
  have hu : 0 < u := ha.trans_le hau
  have hx0 : 0 ≤ x := hb.le.trans hx
  have ha2 : a ^ 2 = (3 : ℝ) ^ (-2 / p) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hu2 : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha.le hau 2
  have hbase : (3 : ℝ) ^ (-2 / p) * b ≤ x * u ^ 2 := by
    rw [← ha2]
    calc
      a ^ 2 * b = b * a ^ 2 := mul_comm _ _
      _ ≤ x * u ^ 2 := mul_le_mul hx hu2 (sq_nonneg a) hx0
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (3 : ℝ) ^ (-2 / p) * b) hbase
    (by linarith : 0 ≤ (p - 2) / 3)
  have hs : 0 ≤ (p - 1) / 2 := by linarith only [hp]
  have hrem := member_power_geometric_lower (by linarith : 3 ≤ p) hx0 hu
  have hrem0 : 0 ≤ powerRemainder p x u :=
    (mul_nonneg hs (Real.rpow_nonneg (mul_nonneg hx0 (sq_nonneg u)) _)).trans hrem
  have hA : (1361 / 1000 : ℝ) ≤ 2 - 1 / cyclicConstant p := by
    linarith only [(FixedTrial.inverse_cyclic_bounds hp).2]
  have hstep := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1361 / 1000) hs)
  have hstep2 := mul_le_mul_of_nonneg_left hrem (by norm_num : (0 : ℝ) ≤ 1361 / 1000)
  have hstep3 := mul_le_mul_of_nonneg_right hA hrem0
  have hval := offDiagonalProfile_uniform hp
  change (21 / 20 : ℝ) < (2 - 1 / cyclicConstant p) * powerRemainder p x u
  nlinarith only [hval, hstep, hstep2, hstep3]

end HlawkaSchatten.AboveExponent.UpperRay
