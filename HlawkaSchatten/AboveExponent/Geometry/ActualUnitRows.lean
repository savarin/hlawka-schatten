/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ColumnHeadCoordinates

/-!
# Actual unit rows and the shared mixed-corner head factor

Every norm and coordinate belongs to one sharp triple. The lower pair
entry in a T column follows from its least input and the triangle bound.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem normalized_power_sum {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < lpNorm p v) : ∑ m : Fin 3, |v m / lpNorm p v| ^ p = 1 := by
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m| ^ p) = lpNorm p v ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']

/-- Every actual input row has its original unit power sum. -/
theorem SharpTriple.input_unit_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) (i : Fin 3) :
    ∑ m, |Y.inputUnit i m| ^ p = 1 :=
  normalized_power_sum hp _ (Y.input_pos i)

/-- Every actual pair row has its original unit power sum. -/
theorem SharpTriple.pair_unit_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) (i : Fin 3) :
    ∑ m, |Y.pairUnit i m| ^ p = 1 :=
  normalized_power_sum hp _ (Y.pair_pos i)

/-- The actual positive diagonal head powers lie in the closed unit interval. -/
theorem SharpTriple.head_power_domains {p : ℝ} (hp : 0 < p) (Y : SharpTriple p)
    (i : Fin 3) (hd : 0 < Y.pairUnit i i) :
    Y.pairUnit i i ^ p ∈ Set.Icc (0 : ℝ) 1 := by
  have hs := Y.pair_unit_power_sum hp i
  have hle := Finset.single_le_sum (fun m _ => Real.rpow_nonneg (abs_nonneg (Y.pairUnit i m)) p)
    (Finset.mem_univ i)
  rw [hs, abs_of_pos hd] at hle
  exact ⟨(Real.rpow_pos_of_pos hd p).le, hle⟩

/-- Factoring each actual head from an input row retains one common head vector. -/
theorem SharpTriple.input_row_at_heads {p : ℝ} (hp : 0 < p) (Y : SharpTriple p)
    (hd : ∀ m : Fin 3, 0 < Y.pairUnit m m) (i : Fin 3) :
    ∑ m, Y.columnAbsRatio m m i ^ p * Y.pairUnit m m ^ p = 1 := by
  have he (m : Fin 3) : Y.columnAbsRatio m m i ^ p * Y.pairUnit m m ^ p =
      |Y.inputUnit i m| ^ p := by
    unfold SharpTriple.columnAbsRatio
    rw [Real.div_rpow (abs_nonneg _) (hd m).le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hd m) p).ne']
  simp only [he]
  exact Y.input_unit_power_sum hp i

private theorem pair_vector {p : ℝ} (Y : SharpTriple p) (i : Fin 3) :
    stationarityPair Y.inputs i = Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by
  ext m
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  fin_cases i <;> simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

/-- Every actual pair at a T column dominates that column's least normalized input. -/
theorem SharpTriple.t_column_pair_ge_least_input {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m) (j : Fin 3) :
    Y.inputUnit i m ≤ Y.pairUnit j m := by
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent, hp]
  have hu : 0 < Y.inputUnit i m := div_pos (hT.1 i) (Y.input_pos i)
  have hn := Y.t_column_input_order hp i m hT (projectionNext j)
  have hv := Y.t_column_input_order hp i m hT (projectionPrev j)
  have htriangle : lpNorm p (stationarityPair Y.inputs j) ≤
      lpNorm p (Y.inputs (projectionNext j)) + lpNorm p (Y.inputs (projectionPrev j)) := by
    rw [pair_vector]
    exact lpNorm_add hp1.le _ _
  have hpair : lpNorm p (stationarityPair Y.inputs j) * Y.pairUnit j m =
      lpNorm p (Y.inputs (projectionNext j)) * Y.inputUnit (projectionNext j) m +
        lpNorm p (Y.inputs (projectionPrev j)) * Y.inputUnit (projectionPrev j) m := by
    unfold SharpTriple.pairUnit SharpTriple.inputUnit
    rw [mul_div_cancel₀ _ (Y.pair_pos j).ne',
      mul_div_cancel₀ _ (Y.input_pos (projectionNext j)).ne',
      mul_div_cancel₀ _ (Y.input_pos (projectionPrev j)).ne', pair_vector]
    rfl
  have h1 := mul_le_mul_of_nonneg_left hn (Y.input_pos (projectionNext j)).le
  have h2 := mul_le_mul_of_nonneg_left hv (Y.input_pos (projectionPrev j)).le
  have h3 := mul_le_mul_of_nonneg_right htriangle hu.le
  apply (mul_le_mul_iff_right₀ (Y.pair_pos j)).mp
  nlinarith only [hpair, h1, h2, h3]

/-- The same T input pays the common head loss for each other actual pair row. -/
theorem SharpTriple.t_column_other_head_power {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) (hT : Y.IsTColumn i i)
    (j : Fin 3) (hji : j ≠ i) (hdj : 0 < Y.pairUnit j j) :
    Y.pairUnit j j ^ p ≤ 1 - |Y.inputUnit i i| ^ p := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hu : 0 < Y.inputUnit i i := div_pos (hT.1 i) (Y.input_pos i)
  have hge := Y.t_column_pair_ge_least_input hp i i hT j
  have hgpos : 0 < Y.pairUnit j i := hu.trans_le hge
  have hpow := Real.rpow_le_rpow hu.le hge hp0.le
  have hs := Y.pair_unit_power_sum hp0 j
  have hsum : |Y.pairUnit j j| ^ p + |Y.pairUnit j i| ^ p ≤ 1 := by
    have ht := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({j, i} : Finset (Fin 3)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun m _ _ => Real.rpow_nonneg (abs_nonneg (Y.pairUnit j m)) p)
    rw [hs] at ht
    simpa only [Finset.sum_pair hji, add_comm] using ht
  rw [abs_of_pos hdj, abs_of_pos hgpos] at hsum
  rw [abs_of_pos hu]
  linarith only [hpow, hsum]

end HlawkaSchatten.AboveExponent
