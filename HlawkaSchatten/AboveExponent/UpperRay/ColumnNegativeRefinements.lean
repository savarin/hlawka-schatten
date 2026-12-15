module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryActualNegativeInitial
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFixed
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnGradientBounds

/-! Original .448 and .44 actual refinements, consuming the reusable actual equation12 once. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem column_input_upper_of_H {s A u : ℝ} (hs : 0 < s) (hA : 0 < A) (hu : 0 ≤ u)
    (hH : A * u ^ s ≤ 1) : u ≤ 1 / A ^ (1 / s) := by
  have hpow := Real.rpow_le_rpow (mul_nonneg hA.le (Real.rpow_nonneg hu s)) hH
    (one_div_nonneg.mpr hs.le)
  rw [Real.mul_rpow hA.le (Real.rpow_nonneg hu s), ← Real.rpow_mul hu,
    mul_one_div_cancel hs.ne', Real.rpow_one, Real.one_rpow] at hpow
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hA (1 / s))).mpr
  nlinarith only [hpow]

theorem column_negative_eq12_payment {x u g : ℝ} (hx : (21 / 100 : ℝ) ≤ x)
    (hu : u ≤ 1)
    (hquad : (1043 / 1000 : ℝ) * ((119 / 100 : ℝ) * x - u * (21 / 100 : ℝ)) ≤
      g * ((1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ)))) :
    (((119 / 100 : ℝ) * x * 1 - u * (21 / 100 : ℝ)) /
      ((1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ)))) *
      (1 + (((1 + (21 / 100 : ℝ)) / 2) ^ (13 / 4 : ℝ)) /
        (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ) ≤ g := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hn : 0 ≤ (119 / 100 : ℝ) * x - u * (21 / 100 : ℝ) := by
    linarith only [hx, hu]
  have hd : 0 < (1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ)) := by positivity
  simp only [mul_one]
  calc
    _ ≤ (((119 / 100 : ℝ) * x - u * (21 / 100 : ℝ)) /
      ((1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ)))) * (1043 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left NegativeEntryFirstBound.root_factor_bound (div_nonneg hn hd.le)
    _ ≤ g := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hd).mpr
      nlinarith only [hquad]

theorem column_actual_negative448 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (htheta : ∀ m, -Y.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal Y.inputs m)
    (hlo : ∀ i m, i ≠ m → (113 / 200 : ℝ) ≤ Y.inputUnit i m)
    (hH : ∀ i m, i ≠ m → (2 - sharpReciprocal p) * (Y.inputUnit i m) ^ (p - 1) ≤ 1)
    (i m : Fin 3) (him : i ≠ m) : -(56 / 125 : ℝ) ≤ Y.pairUnit i m := by
  have hAp : 0 < 2 - sharpReciprocal p := by
    have h := (sharp_upper_ray_reciprocal hp).2.2.2
    linarith only [h]
  have hup (j n : Fin 3) (hjn : j ≠ n) : Y.inputUnit j n ≤
      1 / (2 - sharpReciprocal p) ^ (1 / (p - 1)) :=
    column_input_upper_of_H (by linarith only [hp]) hAp
      (by linarith only [hlo j n hjn]) (hH j n hjn)
  by_cases hneg : Y.pairUnit i m < 0
  · have h := entry_actual_negative_bound hp Y (by norm_num : (0 : ℝ) ≤ 113 / 200)
      (by norm_num : (0 : ℝ) ≤ 1) htheta hlo hup i m him hneg
    have hf := column_negative_eq12_payment (actual_upper_ray_input_gt_021 hp Y m).le
      (by norm_num : (113 / 200 : ℝ) ≤ 1)
      (original_negative_448_quadratic (lpNorm p (Y.inputs m)))
    linarith only [h.trans hf]
  · linarith only [hneg]

theorem column_actual_negative440 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (htheta : ∀ m, -Y.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal Y.inputs m)
    (hlo : ∀ i m, i ≠ m → (5 / 8 : ℝ) ≤ Y.inputUnit i m)
    (hH : ∀ i m, i ≠ m → (2 - sharpReciprocal p) * (Y.inputUnit i m) ^ (p - 1) ≤ 1)
    (i m : Fin 3) (him : i ≠ m) : -(11 / 25 : ℝ) ≤ Y.pairUnit i m := by
  have hAp : 0 < 2 - sharpReciprocal p := by
    have h := (sharp_upper_ray_reciprocal hp).2.2.2
    linarith only [h]
  have hup (j n : Fin 3) (hjn : j ≠ n) : Y.inputUnit j n ≤
      1 / (2 - sharpReciprocal p) ^ (1 / (p - 1)) :=
    column_input_upper_of_H (by linarith only [hp]) hAp
      (by linarith only [hlo j n hjn]) (hH j n hjn)
  by_cases hneg : Y.pairUnit i m < 0
  · have h := entry_actual_negative_bound hp Y (by norm_num : (0 : ℝ) ≤ 5 / 8)
      (by norm_num : (0 : ℝ) ≤ 1) htheta hlo hup i m him hneg
    have hf := column_negative_eq12_payment (actual_upper_ray_input_gt_021 hp Y m).le
      (by norm_num : (5 / 8 : ℝ) ≤ 1)
      (original_negative_440_quadratic (lpNorm p (Y.inputs m)))
    linarith only [h.trans hf]
  · linarith only [hneg]

end HlawkaSchatten.AboveExponent.UpperRay
