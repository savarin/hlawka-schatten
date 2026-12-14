/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Geometry.ActualUnitRows
public import HlawkaSchatten.AboveExponent.Comparison.SupportNonnegative

/-! # The common actual rows used by the all-negative length tests

These identities preserve the same head vector in every row. No lower
input-length bound or upper pair norm is assumed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators

noncomputable def SharpTriple.dddPowerRows {p : ℝ} (Y : SharpTriple p) : Fin 4 → Fin 3 → ℝ :=
  ![fun i => Y.columnTotalRatio i i ^ (p - 1),
    fun i => Y.columnAbsRatio i i 0 ^ (p - 1),
    fun i => Y.columnAbsRatio i i 1 ^ (p - 1),
    fun i => Y.columnAbsRatio i i 2 ^ (p - 1)]

private theorem head_ratio_power {p a d : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hd : 0 < d) :
    d ^ p * ((a / d) ^ (p - 1)) ^ (p / (p - 1)) = a ^ p := by
  have hconj : (p - 1) * (p / (p - 1)) = p := by
    field_simp [(sub_pos.mpr hp).ne']
  rw [← Real.rpow_mul (div_nonneg ha hd.le), hconj, Real.div_rpow ha hd.le]
  field_simp [(Real.rpow_pos_of_pos hd p).ne']

private theorem head_ratio_linear {p a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    d ^ p * (a / d) ^ (p - 1) = d * a ^ (p - 1) := by
  have he : d ^ p = d * d ^ (p - 1) := by
    calc
      d ^ p = d ^ ((p - 1) + 1) := by congr 1; ring
      _ = d ^ (p - 1) * d := by rw [Real.rpow_add hd, Real.rpow_one]
      _ = d * d ^ (p - 1) := mul_comm _ _
  rw [Real.div_rpow ha hd.le, he]
  field_simp [(Real.rpow_pos_of_pos hd (p - 1)).ne']

/-- Each of the four angular rows has exactly the same actual unit mass. -/
theorem SharpTriple.ddd_power_rows_mass {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hd : ∀ i, 0 < Y.pairUnit i i) (h : Fin 4) :
    ∑ i, Y.pairUnit i i ^ p * Y.dddPowerRows h i ^ (p / (p - 1)) = 1 := by
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent, hp]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have ht : (∑ i : Fin 3, stationarityTotal Y.inputs i ^ p) = 1 := by
    have hh := lpNorm_rpow hp0 (stationarityTotal Y.inputs)
    rw [Y.total_one, Real.one_rpow] at hh
    simpa only [Real.norm_eq_abs, abs_of_pos (hw _)] using hh.symm
  have hi (j : Fin 3) : (∑ i : Fin 3, |Y.inputUnit j i| ^ p) = 1 :=
    Y.input_unit_power_sum hp0 j
  fin_cases h
  · change (∑ i : Fin 3, Y.pairUnit i i ^ p *
      ((stationarityTotal Y.inputs i / Y.pairUnit i i) ^ (p - 1)) ^ (p / (p - 1))) = 1
    simp_rw [head_ratio_power hp1 (hw _).le (hd _)]
    exact ht
  · change (∑ i : Fin 3, Y.pairUnit i i ^ p *
      ((|Y.inputUnit 0 i| / Y.pairUnit i i) ^ (p - 1)) ^ (p / (p - 1))) = 1
    simp_rw [head_ratio_power hp1 (abs_nonneg _) (hd _)]
    exact hi 0
  · change (∑ i : Fin 3, Y.pairUnit i i ^ p *
      ((|Y.inputUnit 1 i| / Y.pairUnit i i) ^ (p - 1)) ^ (p / (p - 1))) = 1
    simp_rw [head_ratio_power hp1 (abs_nonneg _) (hd _)]
    exact hi 1
  · change (∑ i : Fin 3, Y.pairUnit i i ^ p *
      ((|Y.inputUnit 2 i| / Y.pairUnit i i) ^ (p - 1)) ^ (p / (p - 1))) = 1
    simp_rw [head_ratio_power hp1 (abs_nonneg _) (hd _)]
    exact hi 2

/-- The weighted total angular row is the ordinary support pairing. -/
theorem SharpTriple.ddd_total_weighted_row {p : ℝ} (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i) (hd : ∀ i, 0 < Y.pairUnit i i) :
    (∑ i, Y.pairUnit i i ^ p * Y.dddPowerRows 0 i) =
      ∑ i, Y.pairUnit i i * stationarityTotal Y.inputs i ^ (p - 1) := by
  apply Finset.sum_congr rfl
  intro i _
  exact head_ratio_linear (hw i).le (hd i)

/-- Holder support uses the same positive head vector and normalized total. -/
theorem SharpTriple.ddd_total_weighted_support {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hd : ∀ i, 0 < Y.pairUnit i i) :
    (∑ i, Y.pairUnit i i ^ p * Y.dddPowerRows 0 i) ≤
      lpNorm p (fun i : Fin 3 => Y.pairUnit i i) := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp0 : 0 < p := by linarith only [hp2]
  have hdn : 0 < lpNorm p (fun i : Fin 3 => Y.pairUnit i i) := by
    apply lpNorm_pos hp0
    intro hz
    have hzero := congrFun hz 0
    exact (hd 0).ne' hzero
  have h := normSupportDefect_nonneg hp2 (fun i : Fin 3 => Y.pairUnit i i)
    (stationarityTotal Y.inputs) hdn (by rw [Y.total_one]; norm_num)
  unfold normSupportDefect at h
  rw [Y.total_one] at h
  simp only [div_one] at h
  have hg (i : Fin 3) : powerGradient p (stationarityTotal Y.inputs i) =
      stationarityTotal Y.inputs i ^ (p - 1) := by
    rw [powerGradient_eq_signedPower]
    simp only [signedPower, sign_pos (hw i), SignType.coe_one, one_mul, abs_of_pos (hw i)]
  simp_rw [hg] at h
  rw [Y.ddd_total_weighted_row hw hd]
  simpa only [mul_comm] using (sub_nonneg.mp h)

end HlawkaSchatten.AboveExponent
