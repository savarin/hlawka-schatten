/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ActualUnitRows

/-!
# Actual common capped rows for the original MAIN support tests

All four rows use the same actual heads. The distinguished T input's
omitted diagonal is paid by the original common pair-row loss.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem head_pos {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m)
    (m : Fin 3) : 0 < Y.pairUnit m m := by
  rcases hlabel m with hd | ht
  · exact (Y.d_column_dominance hp m m (hw m) hd).1
  · exact (hw m).trans (hhead m ht)

private theorem capped_row {p : ℝ} (hp : 0 < p) (v d : Fin 3 → ℝ)
    (hd : ∀ m, 0 < d m) (hd1 : ∀ m, d m ^ p ≤ 1)
    (hunit : (∑ m, |v m| ^ p) = 1) :
    1 ≤ ∑ m, min 1 ((|v m| / d m) ^ p) := by
  have hbound (m : Fin 3) : |v m| ^ p ≤ min 1 ((|v m| / d m) ^ p) := by
    have h1 := Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (v j)) p)
      (Finset.mem_univ m)
    rw [hunit] at h1
    refine le_min h1 ?_
    rw [Real.div_rpow (abs_nonneg _) (hd m).le]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (hd m) p)).mpr
    have hh := mul_le_mul_of_nonneg_left (hd1 m) (Real.rpow_nonneg (abs_nonneg (v m)) p)
    simpa only [mul_one] using hh
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hbound m)
  rw [hunit] at hs
  exact hs

/-- Every actual input row pays its original common capped power budget. -/
theorem SharpTriple.main_input_row_budget {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m)
    (i : Fin 3) :
    1 ≤ ∑ m, min 1 (Y.columnAbsRatio m m i ^ p) := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hd := head_pos hp Y hw hlabel hhead
  exact capped_row hp0 (Y.inputUnit i) (fun m => Y.pairUnit m m) hd
    (fun m => (Y.head_power_domains hp0 m (hd m)).2) (Y.input_unit_power_sum hp0 i)

/-- The SAME actual total row pays its original capped power budget, including ratios above one. -/
theorem SharpTriple.main_total_row_budget {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m) :
    1 ≤ ∑ m, min 1 (Y.columnTotalRatio m m ^ p) := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hd := head_pos hp Y hw hlabel hhead
  have hunit : (∑ m, |stationarityTotal Y.inputs m| ^ p) = 1 := by
    have hh := lpNorm_rpow hp0 (stationarityTotal Y.inputs)
    rw [Y.total_one, Real.one_rpow] at hh
    simpa only [Real.norm_eq_abs] using hh.symm
  have h := capped_row hp0 (stationarityTotal Y.inputs) (fun m => Y.pairUnit m m) hd
    (fun m => (Y.head_power_domains hp0 m (hd m)).2) hunit
  simpa only [SharpTriple.columnTotalRatio, abs_of_pos (hw _)] using h

/-- The original T input row pays its full capped budget after omitting its diagonal. -/
theorem SharpTriple.main_t_omitted_row_budget {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m)
    (hT : Y.IsTColumn 2 2) :
    1 ≤ min 1 (Y.columnAbsRatio 0 0 2 ^ p) + min 1 (Y.columnAbsRatio 1 1 2 ^ p) := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hd := head_pos hp Y hw hlabel hhead
  let X := Y.columnAbsRatio 0 0 2 ^ p
  let Z := Y.columnAbsRatio 1 1 2 ^ p
  let d0 := Y.pairUnit 0 0 ^ p
  let d1 := Y.pairUnit 1 1 ^ p
  let h := |Y.inputUnit 2 2| ^ p
  let F := 1 - h
  have hX : 0 ≤ X := Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hd 0).le) _
  have hZ : 0 ≤ Z := Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hd 1).le) _
  have hd0 := Y.t_column_other_head_power hp 2 hT 0 (by decide) (hd 0)
  have hd1 := Y.t_column_other_head_power hp 2 hT 1 (by decide) (hd 1)
  have hF : 0 < F := (Real.rpow_pos_of_pos (hd 0) p).trans_le hd0
  have hrow := Y.input_row_at_heads hp0 hd 2
  simp only [Fin.sum_univ_three] at hrow
  have he : Y.columnAbsRatio 2 2 2 ^ p * Y.pairUnit 2 2 ^ p = h := by
    dsimp only [SharpTriple.columnAbsRatio, h]
    rw [Real.div_rpow (abs_nonneg _) (hd 2).le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hd 2) p).ne']
  rw [he] at hrow
  have hfirst := mul_le_mul_of_nonneg_left hd0 hX
  have hsecond := mul_le_mul_of_nonneg_left hd1 hZ
  have hsum : 1 ≤ X + Z := by
    apply (mul_le_mul_iff_left₀ hF).mp
    dsimp only [F, h, X, Z] at *
    nlinarith only [hrow, hfirst, hsecond]
  change 1 ≤ min 1 X + min 1 Z
  by_cases hx : 1 ≤ X
  · rw [min_eq_left hx]
    have hz : 0 ≤ min 1 Z := le_min zero_le_one hZ
    linarith only [hz]
  · rw [min_eq_right (le_of_not_ge hx)]
    by_cases hz : 1 ≤ Z
    · rw [min_eq_left hz]
      linarith only [hX]
    · rw [min_eq_right (le_of_not_ge hz)]
      exact hsum

end HlawkaSchatten.AboveExponent
