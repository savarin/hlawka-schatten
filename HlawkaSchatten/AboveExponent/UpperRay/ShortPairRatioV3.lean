module

public import HlawkaSchatten.AboveExponent.UpperRay.NegativePowerConvex
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! The actual original Q7 R^(17/4)/(R-.15)^2 factor, with explicit first and second derivatives. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def shortPairRatio (R : ℝ) : ℝ := R ^ (17 / 4 : ℝ) / (R - 3 / 20) ^ 2
noncomputable def shortPairRatioSlope (R : ℝ) : ℝ :=
  R ^ (13 / 4 : ℝ) * ((9 / 4 : ℝ) * R - 51 / 80) / (R - 3 / 20) ^ 3
noncomputable def shortPairRatioSecond (R : ℝ) : ℝ :=
  R ^ (9 / 4 : ℝ) * ((45 / 16 : ℝ) * (R - 17 / 60) ^ 2 + 17 / 200) / (R - 3 / 20) ^ 4

theorem shortPairRatio_hasDerivAt {R : ℝ} (hR : (3 / 20 : ℝ) < R) :
    HasDerivAt shortPairRatio (shortPairRatioSlope R) R := by
  have hR0 : 0 < R := by linarith only [hR]
  have hd : R - (3 / 20 : ℝ) ≠ 0 := (sub_pos.mpr hR).ne'
  have hpow : R ^ (17 / 4 : ℝ) = R ^ (13 / 4 : ℝ) * R := by
    convert! Real.rpow_add_one hR0.ne' (13 / 4 : ℝ) using 1 <;> norm_num
  have hnum : HasDerivAt (fun x : ℝ => x ^ (17 / 4 : ℝ))
      ((17 / 4 : ℝ) * R ^ (13 / 4 : ℝ)) R := by
    convert! (hasDerivAt_id R).rpow_const (p := (17 / 4 : ℝ)) (Or.inl hR0.ne') using 1 <;> norm_num
  have hden := ((hasDerivAt_id R).sub_const (3 / 20 : ℝ)).pow 2
  norm_num at hden
  have hraw := hnum.div hden (pow_ne_zero 2 hd)
  convert! hraw using 1 <;>
    (try simp only [shortPairRatio, shortPairRatioSlope, Pi.div_apply, Pi.pow_apply, Pi.sub_apply, id_eq])
  all_goals
    try rw [hpow]
    field_simp [hd] <;> ring

theorem shortPairRatioSlope_hasDerivAt {R : ℝ} (hR : (3 / 20 : ℝ) < R) :
    HasDerivAt shortPairRatioSlope (shortPairRatioSecond R) R := by
  have hR0 : 0 < R := by linarith only [hR]
  have hd : R - (3 / 20 : ℝ) ≠ 0 := (sub_pos.mpr hR).ne'
  have hpow : R ^ (13 / 4 : ℝ) = R ^ (9 / 4 : ℝ) * R := by
    convert! Real.rpow_add_one hR0.ne' (9 / 4 : ℝ) using 1 <;> norm_num
  have hnum : HasDerivAt (fun x : ℝ => x ^ (13 / 4 : ℝ))
      ((13 / 4 : ℝ) * R ^ (9 / 4 : ℝ)) R := by
    convert! (hasDerivAt_id R).rpow_const (p := (13 / 4 : ℝ)) (Or.inl hR0.ne') using 1 <;> norm_num
  have hlin := ((hasDerivAt_id R).const_mul (9 / 4 : ℝ)).sub_const (51 / 80 : ℝ)
  have hden := ((hasDerivAt_id R).sub_const (3 / 20 : ℝ)).pow 3
  simp only [id_eq, mul_one] at hlin
  norm_num at hden
  have hraw := (hnum.fun_mul hlin).div hden (pow_ne_zero 3 hd)
  convert! hraw using 1 <;>
    (try simp only [shortPairRatioSlope, shortPairRatioSecond, Pi.div_apply, Pi.pow_apply,
      Pi.sub_apply, Pi.mul_apply, Function.comp_def, id_eq])
  all_goals
    try rw [hpow]
    field_simp [hd] <;> ring

theorem shortPairRatio_convex : ConvexOn ℝ (Ioi (3 / 20 : ℝ)) shortPairRatio := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := shortPairRatioSlope) (f'' := shortPairRatioSecond)
    (convex_Ioi (3 / 20 : ℝ))
  · intro x hx
    exact (shortPairRatio_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (shortPairRatio_hasDerivAt (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact (shortPairRatioSlope_hasDerivAt (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have hx' : (3 / 20 : ℝ) < x := interior_subset hx
    have hx0 : 0 ≤ x := by linarith only [hx']
    unfold shortPairRatioSecond
    positivity

theorem shortPairRatio_monotone : MonotoneOn shortPairRatio (Ici (11 / 25 : ℝ)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := shortPairRatioSlope) (convex_Ici (11 / 25 : ℝ))
  · intro x hx
    have hx' : (11 / 25 : ℝ) ≤ x := hx
    exact (shortPairRatio_hasDerivAt (by linarith only [hx'])).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : (11 / 25 : ℝ) ≤ x := interior_subset hx
    exact (shortPairRatio_hasDerivAt (by linarith only [hx'])).hasDerivWithinAt
  · intro x hx
    have hx' : (11 / 25 : ℝ) ≤ x := interior_subset hx
    have hx0 : 0 ≤ x := by linarith only [hx']
    have hlin : 0 ≤ (9 / 4 : ℝ) * x - 51 / 80 := by linarith only [hx']
    unfold shortPairRatioSlope
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hx0 _) hlin)
      (pow_nonneg (by linarith only [hx'] : 0 ≤ x - 3 / 20) 3)

end HlawkaSchatten.AboveExponent.UpperRay
