module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicDiagonalDecayV3
public import HlawkaSchatten.AboveExponent.UpperRay.DiagonalProfile
public import HlawkaSchatten.AboveExponent.UpperRay.PowerRemainderMonotone

/-! Actual original Q7 diagonal member curvature; only the physical diagonal sign is explicit. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Set Calculus

theorem positive_curvature_scale_transfer {A A0 d T c s : ℝ}
    (hs : 1 < s) (hA0 : 0 < A0) (hA : A0 ≤ A) (hd : 0 < d)
    (hT : 0 < T) (hc : 0 < c) (hTc : T ≤ c) (hTD : T ≤ A * d ^ s) :
    (A0 / c) ^ (1 / s) * T ≤ A * d ^ (s - 1) := by
  have hs0 : 0 < s := by linarith
  have hApos : 0 < A := hA0.trans_le hA
  let r : ℝ := 1 - 1 / s
  have hr : 0 ≤ r := by
    dsimp only [r]
    have hh : 1 / s ≤ 1 := (div_le_one hs0).mpr hs.le
    linarith
  have hD : 0 < A * d ^ s := mul_pos hApos (Real.rpow_pos_of_pos hd _)
  have hfactor : A ^ (1 / s) * (A * d ^ s) ^ r = A * d ^ (s - 1) := by
    rw [Real.mul_rpow hApos.le (Real.rpow_nonneg hd.le s)]
    calc
      A ^ (1 / s) * (A ^ r * (d ^ s) ^ r) =
          (A ^ (1 / s) * A ^ r) * (d ^ s) ^ r := by ring
      _ = A ^ (1 / s + r) * d ^ (s * r) := by
        rw [← Real.rpow_add hApos, ← Real.rpow_mul hd.le]
      _ = A * d ^ (s - 1) := by
        have he1 : 1 / s + r = 1 := by dsimp only [r]; ring
        have he2 : s * r = s - 1 := by dsimp only [r]; field_simp [hs0.ne'] <;> ring
        rw [he1, he2, Real.rpow_one]
  have hroot := Real.rpow_le_rpow hT.le hTc (one_div_nonneg.mpr hs0.le)
  have hdiv := div_le_div_of_nonneg_left hT.le (Real.rpow_pos_of_pos hT (1 / s)) hroot
  have hTr : T / T ^ (1 / s) = T ^ r := by
    dsimp only [r]
    rw [Real.rpow_sub hT, Real.rpow_one]
  have hApow := Real.rpow_le_rpow hA0.le hA (one_div_nonneg.mpr hs0.le)
  have hTpow := Real.rpow_le_rpow hT.le hTD hr
  calc
    _ = A0 ^ (1 / s) * (T / c ^ (1 / s)) := by
      rw [Real.div_rpow hA0.le hc.le]
      ring
    _ ≤ A0 ^ (1 / s) * (T / T ^ (1 / s)) :=
      mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hA0.le _)
    _ = A0 ^ (1 / s) * T ^ r := by rw [hTr]
    _ ≤ A ^ (1 / s) * (A * d ^ s) ^ r :=
      mul_le_mul hApow hTpow (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hApos.le _)
    _ = _ := hfactor

theorem member_diagonal_curvature {p tau x : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p)
    (hx : 0 ≤ x) :
    (169 / 500 : ℝ) * ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4) <
      (2 - 1 / cyclicConstant p) * powerRemainder p x (tau / cyclicA p tau) := by
  let A : ℝ := 2 - 1 / cyclicConstant p
  let d : ℝ := tau / cyclicA p tau
  let h : ℝ := (17 / 4 : ℝ) / p
  let E : ℝ := Real.exp (-(13 / 100 : ℝ) * (p - 17 / 4))
  let T : ℝ := (269 / 1000 : ℝ) * h * E
  have hp0 : 0 < p := by linarith
  have hs : 1 < p - 1 := by linarith
  have hh : 0 < h := by dsimp only [h]; positivity
  have hh1 : h ≤ 1 := (div_le_one hp0).mpr hp
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hp])
  have hT : 0 < T := by dsimp only [T]; positivity
  have hTc : T ≤ (269 / 1000 : ℝ) := by
    have h := mul_le_mul hh1 hE1 (by linarith : 0 ≤ E) (by norm_num : (0 : ℝ) ≤ 1)
    dsimp only [T]
    nlinarith only [h]
  have hA : (1361 / 1000 : ℝ) ≤ A := by
    dsimp only [A]
    linarith only [(FixedTrial.inverse_cyclic_bounds hp).2]
  have hd : 0 < d := by
    have ht0 : 0 < tau := by linarith only [ht.1]
    exact div_pos ht0 (cyclicA_pos ht0.le)
  have hTD : T ≤ A * d ^ (p - 1) := cyclic_diagonal_tangent_lower hp ht hmax
  have hscale := positive_curvature_scale_transfer hs
    (by norm_num : (0 : ℝ) < 1361 / 1000) hA hd hT
    (by norm_num : (0 : ℝ) < 269 / 1000) hTc hTD
  have hrem := powerRemainder_member_lower (by linarith : 2 < p) hx hd.le
  have hremA := mul_le_mul_of_nonneg_left hrem ((by norm_num : (0 : ℝ) ≤ 1361 / 1000).trans hA)
  have hs0 : 0 < p - 1 := by linarith only [hp]
  have hsp : 0 ≤ (p - 1) / p := div_nonneg hs0.le hp0.le
  have hscale2 := mul_le_mul_of_nonneg_left hscale hsp
  have hbudget := mul_lt_mul_of_pos_right (diagonal_curvature_scalar_budget hp) hh
  change (169 / 500 : ℝ) * h * (147 / 200 : ℝ) ^ (p - 17 / 4) < A * powerRemainder p x d
  dsimp only [T] at hscale2
  have hcoef : (1361 / 1000 : ℝ) / (269 / 1000 : ℝ) = (1361 / 269 : ℝ) := by norm_num
  rw [hcoef] at hscale2
  dsimp only [E] at hscale2
  rw [show p - 1 - 1 = p - 2 by ring] at hscale2
  simp only [div_eq_mul_inv] at hbudget hscale2 hremA ⊢
  nlinarith only [hbudget, hscale2, hremA]

end HlawkaSchatten.AboveExponent.UpperRay
