module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnActualBasics

/-! Original acyclic actual bootstrap: small columns first, then the other-small-columns high branch. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

theorem column_actual_small565 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hhead : ∀ m, 0 ≤ Y.pairUnit m m)
    (hc : ∀ m, (133 / 200 : ℝ) ≤ (Y.pairUnit m m) ^ (p - 1))
    (hu : ∀ i m, i ≠ m → 0 ≤ Y.inputUnit i m)
    (hg : ∀ i m, i ≠ m → -(27 / 50 : ℝ) ≤ Y.pairUnit i m)
    (i m : Fin 3) (him : i ≠ m)
    (hsmall : (stationarityTotal Y.inputs m) ^ p ≤ (1 / 2 : ℝ)) :
    (113 / 200 : ℝ) < Y.inputUnit i m := by
  have hk : ∃ k : Fin 3, k ≠ m ∧ k ≠ i := by
    fin_cases i <;> fin_cases m <;> first | exact (him rfl).elim | decide
  obtain ⟨k, hkm, hki⟩ := hk
  have hpar := sharp_upper_ray_reciprocal hp
  have hell : sharpReciprocal p ≤ (639 / 1000 : ℝ) := hpar.2.1.trans hpar.2.2.1.le
  have hz := column_negative_cap_bounds (by norm_num : (0 : ℝ) ≤ 27 / 50) (hg k m hkm)
  have hgeo := column_actual_negative_geometry hp Y k m (hw m).le
  exact column_small_mass_input_of_row_le hp hpar.1.le hell (hw m).le hsmall hz
    (by linarith only [hgeo]) (hu i m him) (hc m)
    (column_actual_row_order hp Y i m k him hki hkm (hw m).le (hu i m him) (hhead m))

theorem column_actual_global565 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hhead : ∀ m, 0 ≤ Y.pairUnit m m)
    (hc : ∀ m, (133 / 200 : ℝ) ≤ (Y.pairUnit m m) ^ (p - 1))
    (hu : ∀ i m, i ≠ m → 0 ≤ Y.inputUnit i m)
    (hg : ∀ i m, i ≠ m → -(27 / 50 : ℝ) ≤ Y.pairUnit i m) :
    (∀ i m, i ≠ m → (113 / 200 : ℝ) < Y.inputUnit i m) ∧
      ∀ i m, i ≠ m → Y.pairUnit i m ≤ (153 / 200 : ℝ) * stationarityTotal Y.inputs m := by
  have hsmall (i m : Fin 3) (him : i ≠ m)
      (hm : (stationarityTotal Y.inputs m) ^ p ≤ (1 / 2 : ℝ)) :=
    column_actual_small565 hp Y hw hhead hc hu hg i m him hm
  have hrhoSmall (i m : Fin 3) (him : i ≠ m)
      (hm : (stationarityTotal Y.inputs m) ^ p ≤ (1 / 2 : ℝ)) :
      Y.pairUnit i m ≤ (153 / 200 : ℝ) * stationarityTotal Y.inputs m :=
    column_actual_rho765 hp Y i m (hw m).le (hsmall i m him hm).le
  have hall (i m : Fin 3) (him : i ≠ m) : (113 / 200 : ℝ) < Y.inputUnit i m := by
    by_cases hm : (stationarityTotal Y.inputs m) ^ p ≤ (1 / 2 : ℝ)
    · exact hsmall i m him hm
    · have ht := column_actual_total_mass hp Y (fun j => (hw j).le) m
      have hn0 := Real.rpow_nonneg (hw (projectionNext m)).le p
      have hp0 := Real.rpow_nonneg (hw (projectionPrev m)).le p
      have hnSmall : (stationarityTotal Y.inputs (projectionNext m)) ^ p ≤ (1 / 2 : ℝ) := by
        linarith only [ht, hp0, hm]
      have hpSmall : (stationarityTotal Y.inputs (projectionPrev m)) ^ p ≤ (1 / 2 : ℝ) := by
        linarith only [ht, hn0, hm]
      have hmn : m ≠ projectionNext m := by fin_cases m <;> decide
      have hmp : m ≠ projectionPrev m := by fin_cases m <;> decide
      have hC := column_actual_head_C hp Y (fun j => (hw j).le) m
        (by norm_num : (153 / 200 : ℝ) ∈ Ioc 0 (153 / 200))
        (by norm_num : (27 / 50 : ℝ) ∈ Icc 0 (27 / 50))
        (by norm_num : (27 / 50 : ℝ) ≤ 153 / 200) (hhead m)
        (hg m (projectionNext m) hmn) (hg m (projectionPrev m) hmp)
        (hrhoSmall m (projectionNext m) hmn hnSmall)
        (hrhoSmall m (projectionPrev m) hmp hpSmall)
      have hk : ∃ k : Fin 3, k ≠ m ∧ k ≠ i := by
        fin_cases i <;> fin_cases m <;> first | exact (him rfl).elim | decide
      obtain ⟨k, hkm, hki⟩ := hk
      have hpar := sharp_upper_ray_reciprocal hp
      have hell : sharpReciprocal p ≤ (639 / 1000 : ℝ) := hpar.2.1.trans hpar.2.2.1.le
      have hz := column_negative_cap_bounds (by norm_num : (0 : ℝ) ≤ 27 / 50) (hg k m hkm)
      have hgeo := column_actual_negative_geometry hp Y k m (hw m).le
      have hwm : (stationarityTotal Y.inputs m) ^ p ≤ 1 := by linarith only [ht, hn0, hp0]
      exact column_global_input565_of_row_le hp hpar.1.le hell (hw m).le hwm hz hgeo
        (hu i m him) (hc m) hC
        (column_actual_row_order hp Y i m k him hki hkm (hw m).le (hu i m him) (hhead m))
  exact ⟨hall, fun i m him => column_actual_rho765 hp Y i m (hw m).le (hall i m him).le⟩

theorem column_actual_H_le_one {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hhead : ∀ m, 0 ≤ Y.pairUnit m m)
    (hu : ∀ i m, i ≠ m → 0 ≤ Y.inputUnit i m)
    (hrho : ∀ i m, i ≠ m → Y.pairUnit i m ≤ (153 / 200 : ℝ) * stationarityTotal Y.inputs m)
    (i m : Fin 3) (him : i ≠ m) :
    (2 - sharpReciprocal p) * (Y.inputUnit i m) ^ (p - 1) ≤ 1 := by
  have hk : ∃ k : Fin 3, k ≠ m ∧ k ≠ i := by
    fin_cases i <;> fin_cases m <;> first | exact (him rfl).elim | decide
  obtain ⟨k, hkm, hki⟩ := hk
  have hc : (Y.pairUnit m m) ^ (p - 1) ≤ 1 := by
    have hm := (le_abs_self _).trans (separation_pair_unit_abs_le_one hp Y m m)
    have h := Real.rpow_le_rpow (hhead m) hm (show 0 ≤ p - 1 by linarith only [hp])
    simpa only [Real.one_rpow] using h
  exact column_stationary_input_power_le_one hp (sharp_upper_ray_p_lambda_gt hp).le
    (hw m).le (hu i m him) hc (hrho k m hkm)
    (column_actual_stationary_off hp Y i m k him hki hkm (hw m).le (hhead m))

end HlawkaSchatten.AboveExponent.UpperRay
