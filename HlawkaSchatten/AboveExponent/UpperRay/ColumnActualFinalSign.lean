module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnActualBasics

/-! The original final diagonal-sign contradiction, with every quantity from the SAME actual quartet. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

theorem column_actual_diagonal_negative {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hhead : ∀ m, 0 ≤ Y.pairUnit m m)
    (hu : ∀ i m, i ≠ m → 0 ≤ Y.inputUnit i m)
    (hg : ∀ i m, i ≠ m → -(11 / 25 : ℝ) ≤ Y.pairUnit i m)
    (hrho : ∀ i m, i ≠ m → Y.pairUnit i m ≤ (357 / 500 : ℝ) * stationarityTotal Y.inputs m)
    (hoff : ∀ i m, i ≠ m → Y.pairUnit i m ≤ (69 / 100 : ℝ))
    (m : Fin 3) : Y.inputUnit m m < 0 := by
  let A := 2 - sharpReciprocal p
  let t := -A * powerGradient p (Y.inputUnit m m)
  have hpar := sharp_upper_ray_reciprocal hp
  have hAp : 0 < A := by dsimp only [A]; linarith only [hpar.2.2.2]
  have hz := upperRayZeta_bounds hp
  have hmn : m ≠ projectionNext m := by fin_cases m <;> decide
  have hmp : m ≠ projectionPrev m := by fin_cases m <;> decide
  have hC := column_actual_head_C hp Y (fun j => (hw j).le) m
    (by norm_num : (357 / 500 : ℝ) ∈ Ioc 0 (153 / 200))
    (by norm_num : (11 / 25 : ℝ) ∈ Icc 0 (27 / 50))
    (by norm_num : (11 / 25 : ℝ) ≤ 357 / 500) (hhead m)
    (hg m (projectionNext m) hmn) (hg m (projectionPrev m) hmp)
    (hrho m (projectionNext m) hmn) (hrho m (projectionPrev m) hmp)
  by_contra hn
  have hU0 : 0 ≤ Y.inputUnit m m := le_of_not_gt hn
  have ht : t ≤ 0 := by
    have hgrad : 0 ≤ powerGradient p (Y.inputUnit m m) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hU0
    dsimp only [t]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hAp.le) hgrad
  have hw1 : stationarityTotal Y.inputs m ≤ 1 :=
    (le_abs_self _).trans (separation_total_abs_le_one hp Y m)
  have hwm : (stationarityTotal Y.inputs m) ^ p ≤ 1 := by
    have h := Real.rpow_le_rpow (hw m).le hw1 (show 0 ≤ p by linarith only [hp])
    simpa only [Real.one_rpow] using h
  have hfloor (i : Fin 3) (him : i ≠ m) :
      (3 / 4 : ℝ) * stationarityTotal Y.inputs m < Y.inputUnit i m := by
    have hstat := separation_stationarity_difference hp Y m i m
    rw [column_gradient_nonneg_eq (by linarith only [hp]) (hhead m)] at hstat
    have hactual : A * powerGradient p (Y.inputUnit i m) =
        (Y.pairUnit m m) ^ (p - 1) - powerGradient p (Y.pairUnit i m) - t := by
      dsimp only [A, t]
      nlinarith only [hstat]
    exact column_final_sign_input075 hp hAp (sharp_upper_ray_A_root_le hp)
      (hw m) hwm (hu i m him) ht (hoff i m him) hC hactual
  have hratio (i : Fin 3) (him : i ≠ m) :
      Y.pairUnit i m ≤ columnSignRatio (upperRayZeta p) * stationarityTotal Y.inputs m := by
    have hbal := separation_input_pair_identity Y i m
    exact column_final_sign_pair_ratio
      ⟨(actual_upper_ray_input_gt_021 hp Y i).le, Y.input_le_one i⟩ hz.1 (Y.pair_pos i)
      (hw m).le (hfloor i him).le (actual_upper_ray_pair_lower8 hp Y i)
      (by linarith only [hbal])
  have hgrad (i : Fin 3) (him : i ≠ m) :
      powerGradient p (Y.pairUnit i m) ≤ columnSignRatio (upperRayZeta p) ^ (p - 1) *
        (stationarityTotal Y.inputs m) ^ (p - 1) :=
    column_final_sign_gradient_bound hp hz.1 (hw m).le (hratio i him)
  have hdiag := Y.stationarity (upper_ray_above_critical hp) m m
  change A * powerGradient p (Y.inputUnit m m) =
    powerGradient p (Y.pairUnit (projectionNext m) m) +
      powerGradient p (Y.pairUnit (projectionPrev m) m) -
        sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) at hdiag
  rw [column_gradient_nonneg_eq (by linarith only [hp]) (hw m).le] at hdiag
  have hpl : (17 / 4 : ℝ) * (639 / 1000 : ℝ) - upperRayZeta p ≤ p * sharpReciprocal p := by
    have h : (17 / 4 : ℝ) * (639 / 1000 : ℝ) - p * sharpReciprocal p ≤ upperRayZeta p :=
      le_max_right _ _
    linarith only [h]
  have hpositive := column_final_sign_positive hp hz hpl (hw m)
    (hgrad (projectionNext m) (Ne.symm hmn)) (hgrad (projectionPrev m) (Ne.symm hmp))
    (show t = sharpReciprocal p * (stationarityTotal Y.inputs m) ^ (p - 1) -
      powerGradient p (Y.pairUnit (projectionNext m) m) -
      powerGradient p (Y.pairUnit (projectionPrev m) m) by
      dsimp only [t]; nlinarith only [hdiag])
  linarith only [ht, hpositive]

end HlawkaSchatten.AboveExponent.UpperRay
