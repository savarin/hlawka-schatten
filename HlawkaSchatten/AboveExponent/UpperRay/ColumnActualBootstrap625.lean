module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnActualBootstrap565
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFinalHead

/-! Original second actual bootstrap and final head/total floors, on the SAME jointly formed quartet. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

theorem column_actual_global625 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hhead : ∀ m, 0 ≤ Y.pairUnit m m)
    (hu : ∀ i m, i ≠ m → 0 ≤ Y.inputUnit i m)
    (hg : ∀ i m, i ≠ m → -(56 / 125 : ℝ) ≤ Y.pairUnit i m)
    (hrho : ∀ i m, i ≠ m → Y.pairUnit i m ≤ (153 / 200 : ℝ) * stationarityTotal Y.inputs m) :
    (∀ i m, i ≠ m → (5 / 8 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) < Y.inputUnit i m) ∧
      ∀ i m, i ≠ m → (5 / 8 : ℝ) < Y.inputUnit i m := by
  have hall (i m : Fin 3) (him : i ≠ m) :
      (5 / 8 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) < Y.inputUnit i m := by
    have hmn : m ≠ projectionNext m := by fin_cases m <;> decide
    have hmp : m ≠ projectionPrev m := by fin_cases m <;> decide
    have hC := column_actual_head_C hp Y (fun j => (hw j).le) m
      (by norm_num : (153 / 200 : ℝ) ∈ Ioc 0 (153 / 200))
      (by norm_num : (56 / 125 : ℝ) ∈ Icc 0 (27 / 50))
      (by norm_num : (56 / 125 : ℝ) ≤ 153 / 200) (hhead m)
      (hg m (projectionNext m) hmn) (hg m (projectionPrev m) hmp)
      (hrho m (projectionNext m) hmn) (hrho m (projectionPrev m) hmp)
    have hk : ∃ k : Fin 3, k ≠ m ∧ k ≠ i := by
      fin_cases i <;> fin_cases m <;> first | exact (him rfl).elim | decide
    obtain ⟨k, hkm, hki⟩ := hk
    have hpar := sharp_upper_ray_reciprocal hp
    have hell : sharpReciprocal p ≤ (639 / 1000 : ℝ) := hpar.2.1.trans hpar.2.2.1.le
    have hz := column_negative_cap_bounds (by norm_num : (0 : ℝ) ≤ 56 / 125) (hg k m hkm)
    have hgeo := column_actual_negative_geometry hp Y k m (hw m).le
    have hw1 : stationarityTotal Y.inputs m ≤ 1 :=
      (le_abs_self _).trans (separation_total_abs_le_one hp Y m)
    have hwm : (stationarityTotal Y.inputs m) ^ p ≤ 1 := by
      have h := Real.rpow_le_rpow (hw m).le hw1 (show 0 ≤ p by linarith only [hp])
      simpa only [Real.one_rpow] using h
    exact column_global_input625_of_row_le hp hpar.1.le hell (hw m).le hwm hz hgeo
      (hu i m him) hC
      (column_actual_row_order hp Y i m k him hki hkm (hw m).le (hu i m him) (hhead m))
  refine ⟨hall, ?_⟩
  intro i m him
  have hs0 : 0 < p - 1 := by linarith only [hp]
  have hratio : (13 / 4 : ℝ) / (p - 1) ≤ 1 :=
    (div_le_one hs0).mpr (by linarith only [hp])
  have hb := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num : (5 / 8 : ℝ) ≤ 1) hratio
  rw [Real.rpow_one] at hb
  exact hb.trans_lt (hall i m him)

theorem column_actual_rho714 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (i m : Fin 3) (hw : 0 ≤ stationarityTotal Y.inputs m)
    (hu : (5 / 8 : ℝ) ≤ Y.inputUnit i m) :
    Y.pairUnit i m ≤ (357 / 500 : ℝ) * stationarityTotal Y.inputs m := by
  have hn : lpNorm p (Y.inputs i) ∈ Icc (21 / 100 : ℝ) 1 :=
    ⟨(actual_upper_ray_input_gt_021 hp Y i).le, Y.input_le_one i⟩
  have hlin := actual_upper_ray_pair_lower8 hp Y i
  have hz := (upperRayZeta_bounds hp).1
  have hlinear : (7 / 5 : ℝ) - (87 / 100 : ℝ) * lpNorm p (Y.inputs i) ≤
      lpNorm p (stationarityPair Y.inputs i) := by linarith only [hlin, hz]
  have hwm : stationarityTotal Y.inputs m ∈ Icc (0 : ℝ) 1 :=
    ⟨hw, (le_abs_self _).trans (separation_total_abs_le_one hp Y m)⟩
  have hbal := separation_input_pair_identity Y i m
  exact column_rho714_actual_off hn (Y.pair_pos i) hlinear hu hwm (by linarith only [hbal])

theorem column_actual_head928 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hhead : ∀ m, 0 ≤ Y.pairUnit m m)
    (hg : ∀ i m, i ≠ m → -(11 / 25 : ℝ) ≤ Y.pairUnit i m)
    (hrho : ∀ i m, i ≠ m → Y.pairUnit i m ≤ (357 / 500 : ℝ) * stationarityTotal Y.inputs m)
    (m : Fin 3) : (116 / 125 : ℝ) < Y.pairUnit m m := by
  have hmn : m ≠ projectionNext m := by fin_cases m <;> decide
  have hmp : m ≠ projectionPrev m := by fin_cases m <;> decide
  have hbound (j : Fin 3) : stationarityTotal Y.inputs j ∈ Icc (0 : ℝ) 1 :=
    ⟨(hw j).le, (le_abs_self _).trans (separation_total_abs_le_one hp Y j)⟩
  have hb : Y.pairUnit m m ∈ Icc (0 : ℝ) 1 :=
    ⟨hhead m, (le_abs_self _).trans (separation_pair_unit_abs_le_one hp Y m m)⟩
  have ht := column_actual_total_mass hp Y (fun j => (hw j).le) m
  have hmass : (stationarityTotal Y.inputs (projectionNext m)) ^ p +
      (stationarityTotal Y.inputs (projectionPrev m)) ^ p ≤ 1 := by
    have h0 := Real.rpow_nonneg (hw m).le p
    linarith only [ht, h0]
  exact column_actual_final_head hp hb (hbound _) (hbound _) hmass
    (hg m (projectionNext m) hmn) (hg m (projectionPrev m) hmp)
    (hrho m (projectionNext m) hmn) (hrho m (projectionPrev m) hmp)
    (column_actual_pair_mass hp Y m (hhead m))

theorem column_actual_total024 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hhead : ∀ m, (116 / 125 : ℝ) ≤ Y.pairUnit m m)
    (htheta : ∀ m, -Y.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal Y.inputs m)
    (m : Fin 3) : (6 / 25 : ℝ) < stationarityTotal Y.inputs m := by
  have hP := actual_upper_ray_pair_length_floor10 hp Y m
  have hS := actual_upper_ray_sum_gt hp Y
  have hP0 : (57 / 100 : ℝ) ≤ lpNorm p (stationarityPair Y.inputs m) := by
    linarith only [hP, hS]
  have hbal := separation_input_pair_identity Y m m
  exact column_final_total_floor hP0 (hhead m) ⟨(Y.input_pos m).le, Y.input_le_one m⟩
    (hw m).le (htheta m) (by linarith only [hbal])

end HlawkaSchatten.AboveExponent.UpperRay
