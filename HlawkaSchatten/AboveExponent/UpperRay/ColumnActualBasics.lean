module

public import HlawkaSchatten.AboveExponent.UpperRay.SeparationUnitCoordinates
public import HlawkaSchatten.AboveExponent.UpperRay.ActualQ3FinalLengths
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnRho765Roots
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnRowOrder
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnSignPhysicalRulesV2

/-! Same-quartet column identities and their exact actual consumers; no free row or norm budget. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

private theorem column_cyclic_sum (f : Fin 3 → ℝ) (m : Fin 3) :
    (∑ j, f j) = f m + f (projectionNext m) + f (projectionPrev m) := by
  fin_cases m <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

theorem column_actual_total_mass {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (Y : SharpTriple p) (hw : ∀ m, 0 ≤ stationarityTotal Y.inputs m) (m : Fin 3) :
    (stationarityTotal Y.inputs m) ^ p +
      (stationarityTotal Y.inputs (projectionNext m)) ^ p +
      (stationarityTotal Y.inputs (projectionPrev m)) ^ p = 1 := by
  have h := lpNorm_rpow (by linarith only [hp] : 0 < p) (stationarityTotal Y.inputs)
  rw [Y.total_one, Real.one_rpow] at h
  have hab (j : Fin 3) : |stationarityTotal Y.inputs j| = stationarityTotal Y.inputs j :=
    abs_of_nonneg (hw j)
  have hs : (∑ j, (stationarityTotal Y.inputs j) ^ p) = 1 := by
    simpa only [Real.norm_eq_abs, hab] using h.symm
  rwa [column_cyclic_sum (fun j => (stationarityTotal Y.inputs j) ^ p) m] at hs

theorem column_actual_pair_mass {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (Y : SharpTriple p) (m : Fin 3) (hhead : 0 ≤ Y.pairUnit m m) :
    (Y.pairUnit m m) ^ p + |Y.pairUnit m (projectionNext m)| ^ p +
      |Y.pairUnit m (projectionPrev m)| ^ p = 1 := by
  have h := separation_pair_unit_power_sum (by linarith only [hp]) Y m
  rw [column_cyclic_sum (fun j => |Y.pairUnit m j| ^ p) m, abs_of_nonneg hhead] at h
  exact h

theorem column_actual_head_C {p rho g : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (Y : SharpTriple p) (hw : ∀ m, 0 ≤ stationarityTotal Y.inputs m) (m : Fin 3)
    (hrho : rho ∈ Ioc (0 : ℝ) (153 / 200 : ℝ))
    (hg : g ∈ Icc (0 : ℝ) (27 / 50 : ℝ)) (hgr : g ≤ rho)
    (hhead : 0 ≤ Y.pairUnit m m)
    (hneg0 : -g ≤ Y.pairUnit m (projectionNext m))
    (hneg1 : -g ≤ Y.pairUnit m (projectionPrev m))
    (hup0 : Y.pairUnit m (projectionNext m) ≤ rho * stationarityTotal Y.inputs (projectionNext m))
    (hup1 : Y.pairUnit m (projectionPrev m) ≤ rho * stationarityTotal Y.inputs (projectionPrev m)) :
    1 - (91 / 100 : ℝ) * oldColumnMass rho g ((stationarityTotal Y.inputs m) ^ p) ≤
      (Y.pairUnit m m) ^ (p - 1) := by
  have ht := column_actual_total_mass hp Y hw m
  have hp0 : 0 < p := by linarith only [hp]
  have hX : (stationarityTotal Y.inputs m) ^ p ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact Real.rpow_nonneg (hw m) p
    · have h0 := Real.rpow_nonneg (hw (projectionNext m)) p
      have h1 := Real.rpow_nonneg (hw (projectionPrev m)) p
      linarith only [ht, h0, h1]
  exact column_actual_signed_head_lower hp hrho.1 hrho.2 hg.1 hg.2 hgr hX
    hhead (hw _) (hw _) ht (column_actual_pair_mass hp Y m hhead) hneg0 hneg1 hup0 hup1

theorem column_actual_stationary_off {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (Y : SharpTriple p) (i m k : Fin 3) (him : i ≠ m) (hki : k ≠ i) (hkm : k ≠ m)
    (hw : 0 ≤ stationarityTotal Y.inputs m) (hhead : 0 ≤ Y.pairUnit m m) :
    (2 - sharpReciprocal p) * powerGradient p (Y.inputUnit i m) =
      (Y.pairUnit m m) ^ (p - 1) + powerGradient p (Y.pairUnit k m) -
        sharpReciprocal p * (stationarityTotal Y.inputs m) ^ (p - 1) := by
  have hcases : ((projectionNext i = m ∧ projectionPrev i = k) ∨
      (projectionNext i = k ∧ projectionPrev i = m)) := by
    fin_cases i <;> fin_cases m <;> fin_cases k <;>
      first | exact (him rfl).elim | exact (hki rfl).elim | exact (hkm rfl).elim | decide
  have hstat := Y.stationarity (upper_ray_above_critical hp) i m
  change (2 - sharpReciprocal p) * powerGradient p (Y.inputUnit i m) =
    powerGradient p (Y.pairUnit (projectionNext i) m) +
      powerGradient p (Y.pairUnit (projectionPrev i) m) -
        sharpReciprocal p * powerGradient p (stationarityTotal Y.inputs m) at hstat
  have he : powerGradient p (Y.pairUnit (projectionNext i) m) +
      powerGradient p (Y.pairUnit (projectionPrev i) m) =
        powerGradient p (Y.pairUnit m m) + powerGradient p (Y.pairUnit k m) := by
    rcases hcases with ⟨hn, hp⟩ | ⟨hn, hp⟩
    · rw [hn, hp]
    · rw [hn, hp]; ring
  rw [he, column_gradient_nonneg_eq (by linarith only [hp]) hhead,
    column_gradient_nonneg_eq (by linarith only [hp]) hw] at hstat
  exact hstat

theorem column_actual_row_order {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (Y : SharpTriple p) (i m k : Fin 3) (him : i ≠ m) (hki : k ≠ i) (hkm : k ≠ m)
    (hw : 0 ≤ stationarityTotal Y.inputs m) (hu : 0 ≤ Y.inputUnit i m)
    (hhead : 0 ≤ Y.pairUnit m m) :
    (Y.pairUnit m m) ^ (p - 1) ≤ (2 - sharpReciprocal p) * (Y.inputUnit i m) ^ (p - 1) +
      sharpReciprocal p * (stationarityTotal Y.inputs m) ^ (p - 1) +
      (max 0 (-Y.pairUnit k m)) ^ (p - 1) := by
  have hstat := column_actual_stationary_off hp Y i m k him hki hkm hw hhead
  rw [column_gradient_nonneg_eq (by linarith only [hp]) hu] at hstat
  have hcap := column_negative_cap_gradient (p := p) (B := Y.pairUnit k m)
    (by linarith only [hp])
  linarith only [hstat, hcap]

theorem column_actual_negative_geometry {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (Y : SharpTriple p) (k m : Fin 3) (hw : 0 ≤ stationarityTotal Y.inputs m) :
    stationarityTotal Y.inputs m + (57 / 100 : ℝ) * max 0 (-Y.pairUnit k m) ≤ 1 := by
  by_cases hB : 0 ≤ Y.pairUnit k m
  · rw [max_eq_left (by linarith only [hB] : -Y.pairUnit k m ≤ 0), mul_zero, add_zero]
    exact (le_abs_self _).trans (separation_total_abs_le_one hp Y m)
  · have hneg : Y.pairUnit k m < 0 := lt_of_not_ge hB
    rw [max_eq_right (by linarith only [hneg] : 0 ≤ -Y.pairUnit k m)]
    have hP := actual_upper_ray_pair_length_floor10 hp Y k
    have hS := actual_upper_ray_sum_gt hp Y
    have hP0 : (57 / 100 : ℝ) ≤ lpNorm p (stationarityPair Y.inputs k) := by
      linarith only [hP, hS]
    have hraw : Y.inputs k m ≤ 1 :=
      ((le_abs_self _).trans (norm_apply_le_lpNorm (by linarith only [hp] : 1 ≤ p)
        (Y.inputs k) m)).trans (Y.input_le_one k)
    have hbal := separation_input_pair_identity Y k m
    have hi : lpNorm p (Y.inputs k) * Y.inputUnit k m = Y.inputs k m := by
      unfold SharpTriple.inputUnit
      rw [mul_div_cancel₀ _ (Y.input_pos k).ne']
    rw [hi] at hbal
    have hPz := mul_le_mul_of_nonneg_right hP0
      (by linarith only [hneg] : 0 ≤ -Y.pairUnit k m)
    nlinarith only [hPz, hraw, hbal]

theorem column_actual_rho765 {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 ≤ stationarityTotal Y.inputs m)
    (hu : (113 / 200 : ℝ) ≤ Y.inputUnit i m) :
    Y.pairUnit i m ≤ (153 / 200 : ℝ) * stationarityTotal Y.inputs m := by
  have hn : lpNorm p (Y.inputs i) ∈ Icc (21 / 100 : ℝ) 1 :=
    ⟨(actual_upper_ray_input_gt_021 hp Y i).le, Y.input_le_one i⟩
  have hlin := actual_upper_ray_pair_lower8 hp Y i
  have hz := (upperRayZeta_bounds hp).1
  have hlinear : (7 / 5 : ℝ) - (87 / 100 : ℝ) * lpNorm p (Y.inputs i) ≤
      lpNorm p (stationarityPair Y.inputs i) := by linarith only [hlin, hz]
  have hwm : stationarityTotal Y.inputs m ∈ Icc (0 : ℝ) 1 :=
    ⟨hw, (le_abs_self _).trans (separation_total_abs_le_one hp Y m)⟩
  have hbal := separation_input_pair_identity Y i m
  exact column_rho765_actual_off hn (Y.pair_pos i) hlinear (actual_upper_ray_L_pair hp Y i)
    hu hwm (by linarith only [hbal])

end HlawkaSchatten.AboveExponent.UpperRay
