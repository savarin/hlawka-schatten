/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Calculus.DDDAngularAlgebra
public import HlawkaSchatten.AboveExponent.Calculus.DDDAngularSign
public import HlawkaSchatten.AboveExponent.Geometry.DDDActualRows
public import HlawkaSchatten.AboveExponent.Geometry.DColumnPhysical

/-! # Actual all-negative angular bounds

All four row masses and every column charge belong to the same sharp
triple. The head-mass, total-entry and angular-sign bounds are internal.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators

private theorem actual_charged {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i) (hD : ∀ i, Y.IsDColumn i i)
    (h : Fin 4) (i : Fin 3) :
    dddCharges (sharpReciprocal p) h * Y.dddPowerRows h i ≤ 1 := by
  have hc := Y.d_column_charged_ratios_lt_one hp i i (hw i) (hD i)
  fin_cases h
  · exact hc.1.le
  · exact (hc.2 0).le
  · exact (hc.2 1).le
  · exact (hc.2 2).le

private theorem actual_budget {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i) (hD : ∀ i, Y.IsDColumn i i)
    (i : Fin 3) :
    (∑ h : Fin 4, dddCharges (sharpReciprocal p) h * Y.dddPowerRows h i) = 2 := by
  have hh := Y.d_column_angular_budget hp i i (hw i) (hD i)
  convert hh using 1 <;>
    simp [dddCharges, SharpTriple.dddPowerRows, SharpTriple.columnTotalRatio,
      SharpTriple.columnAbsRatio, Fin.sum_univ_succ, Fin.sum_univ_three] <;> ring

/-- The same actual diagonal heads have the quantitative mass used in the length proof. -/
theorem SharpTriple.ddd_head_mass {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD : ∀ i, Y.IsDColumn i i) :
    3 - sharpReciprocal p ≤ ∑ i, Y.pairUnit i i ^ p := by
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hq : 1 ≤ p / (p - 1) := (le_div_iff₀ hs).mpr (by linarith)
  have hd (i : Fin 3) : 0 < Y.pairUnit i i :=
    (Y.d_column_dominance hp i i (hw i) (hD i)).1
  apply ddd_head_mass_lower hl.1.le hl.2.le hq
    (fun i => Y.pairUnit i i ^ p) Y.dddPowerRows
  · intro i
    exact (Real.rpow_pos_of_pos (hd i) p).le
  · intro h i
    fin_cases h
    · exact Real.rpow_nonneg (div_nonneg (hw i).le (hd i).le) _
    · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hd i).le) _
    · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hd i).le) _
    · exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hd i).le) _
  · exact actual_charged hp Y hw hD
  · exact actual_budget hp Y hw hD
  · exact Y.ddd_power_rows_mass hp hw hd

private theorem actual_head_weighted {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hd : ∀ i, 0 < Y.pairUnit i i) (i : Fin 3) :
    Y.pairUnit i i ^ p * Y.dddPowerRows 0 i ≤ 1 := by
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent, hp]
  have hd1 : Y.pairUnit i i ≤ 1 := by
    unfold SharpTriple.pairUnit
    apply (div_le_one (Y.pair_pos i)).mpr
    have hh := norm_apply_le_lpNorm hp1.le (stationarityPair Y.inputs i) i
    have ha : |stationarityPair Y.inputs i i| ≤ lpNorm p (stationarityPair Y.inputs i) := by
      simpa only [Real.norm_eq_abs] using hh
    exact (le_abs_self _).trans ha
  have hw1 : stationarityTotal Y.inputs i ≤ 1 := by
    have hh := norm_apply_le_lpNorm hp1.le (stationarityTotal Y.inputs) i
    rw [Y.total_one, Real.norm_eq_abs, abs_of_pos (hw i)] at hh
    exact hh
  have hwp := Real.rpow_le_one (hw i).le hw1 (sub_pos.mpr hp1).le
  have he : Y.pairUnit i i ^ p * Y.dddPowerRows 0 i =
      Y.pairUnit i i * stationarityTotal Y.inputs i ^ (p - 1) := by
    have hpow : Y.pairUnit i i ^ p = Y.pairUnit i i * Y.pairUnit i i ^ (p - 1) := by
      calc
        _ = Y.pairUnit i i ^ ((p - 1) + 1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add (hd i), Real.rpow_one]; ring
    change Y.pairUnit i i ^ p *
      (stationarityTotal Y.inputs i / Y.pairUnit i i) ^ (p - 1) = _
    rw [Real.div_rpow (hw i).le (hd i).le, hpow]
    field_simp [(Real.rpow_pos_of_pos (hd i) (p - 1)).ne']
  rw [he]
  exact (mul_le_mul_of_nonneg_right hd1
    (Real.rpow_nonneg (hw i).le _)).trans (by simpa only [one_mul] using hwp)

/-- Every total angular entry has the original uniform cap two. -/
theorem SharpTriple.ddd_total_entry_le_two {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD : ∀ i, Y.IsDColumn i i) (i : Fin 3) : Y.dddPowerRows 0 i ≤ 2 := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hd (j : Fin 3) : 0 < Y.pairUnit j j :=
    (Y.d_column_dominance hp j j (hw j) (hD j)).1
  apply ddd_total_ratio_cap_of_head_mass (fun j => Y.pairUnit j j ^ p)
    (Y.dddPowerRows 0) (fun j => (Y.head_power_domains hp0 j (hd j)).2)
    (fun j => Real.rpow_nonneg (div_nonneg (hw j).le (hd j).le) _)
    (Y.ddd_head_mass hp hw hD) (actual_charged hp Y hw hD 0)
    (actual_head_weighted hp Y hw hd) i

/-- The quantitative total-row bound is retained for the peak proof. -/
theorem SharpTriple.ddd_total_sum_lt_five_halves {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD : ∀ i, Y.IsDColumn i i) : (∑ i, Y.dddPowerRows 0 i) < 5 / 2 := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hd (i : Fin 3) : 0 < Y.pairUnit i i :=
    (Y.d_column_dominance hp i i (hw i) (hD i)).1
  apply ddd_total_row_sum_lt_five_halves hp (sharpReciprocal_pos_and_lt_one hp).1
    (fun i => Y.pairUnit i i ^ p) (Y.dddPowerRows 0)
    (fun i => (Y.head_power_domains hp0 i (hd i)).1)
    (fun i => (Y.head_power_domains hp0 i (hd i)).2)
    (Y.ddd_head_mass hp hw hD) (actual_charged hp Y hw hD 0)
  simpa only [lpNorm, Real.norm_eq_abs, abs_of_pos (hd _)] using
    Y.ddd_total_weighted_support hp hw hd

end HlawkaSchatten.AboveExponent
