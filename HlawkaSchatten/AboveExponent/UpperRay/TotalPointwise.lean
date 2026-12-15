module

public import HlawkaSchatten.AboveExponent.UpperRay.TotalNegativeBudget
public import HlawkaSchatten.AboveExponent.UpperRay.PowerRemainderMonotone
public import HlawkaSchatten.AboveExponent.UpperRay.PowerRemainderBelow
public import HlawkaSchatten.AboveExponent.UpperRay.UnitTotalVarianceV2
public import HlawkaSchatten.AboveExponent.UpperRay.SharpBase

/-! Actual Q7 total curvature. The original Q5 physical total-coordinate floor remains explicit. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Calculus Geometry

theorem total_positive_curvature {p w : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hw : (3 : ℝ) ^ (-(1 / p)) ≤ w) :
    (23 / 40 : ℝ) * ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4) <
      (1 / cyclicConstant p) * powerRemainder p w ((3 : ℝ) ^ (-(1 / p))) := by
  let a : ℝ := (3 : ℝ) ^ (-(1 / p))
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have hLambda : 0 ≤ 1 / cyclicConstant p :=
    (one_div_pos.mpr (zero_lt_one.trans_le (one_le_cyclicConstant (by linarith : 1 < p)))).le
  have hrem := powerRemainder_above_reference (by linarith : 2 < p) ha.le hw
  have haPow : a ^ (p - 2) = 1 / (3 * a ^ 2) := cyclic_a_power_minus_two hp0
  calc
    _ < (1 / cyclicConstant p) * (p - 1) / (6 * a ^ 2) := total_positive_scalar_budget hp
    _ = (1 / cyclicConstant p) * ((p - 1) / 2 * a ^ (p - 2)) := by
      rw [haPow]
      field_simp [ha.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrem hLambda

theorem total_floor_curvature {p w : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (hw : (6 / 25 : ℝ) ≤ w) :
    (169 / 500 : ℝ) * ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4) <
      (1 / cyclicConstant p) * powerRemainder p w ((3 : ℝ) ^ (-(1 / p))) := by
  let a : ℝ := (3 : ℝ) ^ (-(1 / p))
  let x : ℝ := (6 / 25 : ℝ) / a
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have haL : (193 / 250 : ℝ) < a := cyclic_a_upper_ray_lower hp
  have hsmall : (6 / 25 : ℝ) < a := by linarith only [haL]
  have hLambda : 0 ≤ 1 / cyclicConstant p :=
    (one_div_pos.mpr (zero_lt_one.trans_le (one_le_cyclicConstant (by linarith : 1 < p)))).le
  have hInv : 1 / p ≤ (4 / 17 : ℝ) := (div_le_iff₀ hp0).mpr (by linarith only [hp])
  have hnum : (13 / 17 : ℝ) - x ≤ 1 - x - 1 / p := by linarith only [hInv]
  have hf := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnum (Real.rpow_nonneg ha.le (p - 2))) (sq_nonneg (1 - x))
  have hbelow := powerRemainder_below_reference_lower (by linarith : 2 < p) ha hsmall
  have hmono := powerRemainder_first_monotone (by linarith : 2 < p) ha.le
    (by norm_num : (0 : ℝ) ≤ 6 / 25) (by linarith : 0 ≤ w) hw
  have haPow : a ^ (p - 2) = 1 / (3 * a ^ 2) := cyclic_a_power_minus_two hp0
  have hlower : (1 / (3 * a ^ 2)) * (((13 / 17 : ℝ) - x) / (1 - x) ^ 2) ≤
      powerRemainder p w a := by
    calc
      _ = a ^ (p - 2) * ((13 / 17 : ℝ) - x) / (1 - x) ^ 2 := by rw [haPow]; ring
      _ ≤ a ^ (p - 2) * (1 - x - 1 / p) / (1 - x) ^ 2 := hf
      _ ≤ powerRemainder p (6 / 25 : ℝ) a := hbelow
      _ ≤ _ := hmono
  have hmul := mul_le_mul_of_nonneg_left hlower hLambda
  have hbudget := total_negative_scalar_budget hp
  change (169 / 500 : ℝ) * ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4) <
    (1 / cyclicConstant p) / (3 * a ^ 2) * (((13 / 17 : ℝ) - x) / (1 - x) ^ 2) at hbudget
  change (169 / 500 : ℝ) * ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4) <
    (1 / cyclicConstant p) * powerRemainder p w a
  have hbudget' : (169 / 500 : ℝ) * ((17 / 4 : ℝ) / p) *
      (147 / 200 : ℝ) ^ (p - 17 / 4) <
      (1 / cyclicConstant p) * ((1 / (3 * a ^ 2)) *
        (((13 / 17 : ℝ) - x) / (1 - x) ^ 2)) := by
    convert! hbudget using 1 <;> ring
  exact hbudget'.trans_le hmul

theorem total_unit_upper_ray_variance {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (X : Fin 3 → ℝ)
    (hX : powerSum p X = 1) (hfloor : ∀ i, (6 / 25 : ℝ) ≤ X i) :
    let a := (3 : ℝ) ^ (-(1 / p))
    let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
    F * (39 / 100 : ℝ) *
      ((X 0 - a) ^ 2 + (X 1 - a) ^ 2 + (X 2 - a) ^ 2 -
        ((X 0 - a) + (X 1 - a) + (X 2 - a)) ^ 2 / 3) ≤
      (1 / cyclicConstant p) * (1 - powerPair p (fun _ : Fin 3 => a) X) := by
  let a : ℝ := (3 : ℝ) ^ (-(1 / p))
  let F : ℝ := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have haunit : 3 * a ^ p = 1 := by
    have h := cyclic_a_power_normalization hp0
    change a ^ p = (1 / 3 : ℝ) at h
    linarith only [h]
  apply total_unit_defect_variance X (by linarith : 2 < p) ha.le hF hX haunit
  · intro i hi
    have hh := (total_positive_curvature hp (show a ≤ X i by linarith only [hi])).le
    dsimp only [F]
    nlinarith only [hh]
  · intro i _hi
    have hh := (total_floor_curvature hp (hfloor i)).le
    dsimp only [F]
    nlinarith only [hh]

theorem sharp_total_upper_ray_variance {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (hfloor : ∀ i, (6 / 25 : ℝ) ≤ stationarityTotal Y.inputs i) :
    let a := (3 : ℝ) ^ (-(1 / p))
    let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
    let X := stationarityTotal Y.inputs
    F * (39 / 100 : ℝ) *
      ((X 0 - a) ^ 2 + (X 1 - a) ^ 2 + (X 2 - a) ^ 2 -
        ((X 0 - a) + (X 1 - a) + (X 2 - a)) ^ 2 / 3) ≤
      (1 / cyclicConstant p) * (1 - powerPair p (fun _ : Fin 3 => a) X) := by
  have h := lpNorm_rpow (by linarith : 0 < p) (stationarityTotal Y.inputs)
  rw [Y.total_one, Real.one_rpow] at h
  have hX : powerSum p (stationarityTotal Y.inputs) = 1 := by
    simpa only [powerSum, Real.norm_eq_abs] using h.symm
  exact total_unit_upper_ray_variance hp _ hX hfloor

end HlawkaSchatten.AboveExponent.UpperRay
