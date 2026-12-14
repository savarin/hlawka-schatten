/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ColumnHeadCoordinates
public import HlawkaSchatten.AboveExponent.Geometry.PairLengthBounds
public import HlawkaSchatten.AboveExponent.Calculus.CornerShortBounds
public import HlawkaSchatten.AboveExponent.Calculus.MixedCornerBootstrap
public import HlawkaSchatten.AboveExponent.Calculus.MixedCornerCoefficient

/-!
# The actual two-short-column bootstrap

Both short columns refer to the same sharp triple, heads and own norms.
One short column is D and the other is either D or T. No long-column
classification or independent scalar profile is assumed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def SharpTriple.shortCornerSize {p : ℝ} (Y : SharpTriple p) (isT : Bool) : ℝ :=
  (Y.columnAbsRatio 1 1 1 ^ (p - 1) + Y.columnAbsRatio 1 1 2 ^ (p - 1) +
    Y.columnAbsRatio 2 2 1 ^ (p - 1) +
      (if isT then -1 else 1) * Y.columnAbsRatio 2 2 2 ^ (p - 1)) ^ (1 / (p - 1))

/-- The original quantitative bootstrap is discharged on the actual two short columns. -/
theorem SharpTriple.actual_short_corner_bootstrap {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (Y : SharpTriple p) (isT : Bool)
    (hw1 : 0 < stationarityTotal Y.inputs 1) (hw2 : 0 < stationarityTotal Y.inputs 2)
    (hD : Y.IsDColumn 1 1)
    (hkind : if isT then Y.IsTColumn 2 2 else Y.IsDColumn 2 2)
    (hhead : isT = true → stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (hR : lpNorm p (Y.inputs 1) + lpNorm p (Y.inputs 2) ≤ (4 / 25 : ℝ)) :
    let a := lpNorm p (Y.inputs 0)
    let R := lpNorm p (Y.inputs 1) + lpNorm p (Y.inputs 2)
    let Q := Y.shortCornerSize isT
    (23 / 25 : ℝ) < a ∧ 0 ≤ Q ∧ Q < 1 / 2 ∧
      1 - a ≤ R * Q ∧
      a * Q ^ (p - 2) ≤ ((283 / 200 : ℝ) * (p - 1)) * R ∧
      Q ^ p ≤ (((283 / 200 : ℝ) * (p - 1)) * R / (23 / 25 : ℝ)) ^ (p / (p - 2)) ∧
      Q ^ p < R := by
  let s := p - 1
  let a := lpNorm p (Y.inputs 0)
  let b := lpNorm p (Y.inputs 1)
  let m := lpNorm p (Y.inputs 2)
  let R := b + m
  let k := sharpReciprocal p / (2 - sharpReciprocal p)
  let u := Y.columnAbsRatio 1 1 0
  let X := Y.columnAbsRatio 1 1 1
  let Z := Y.columnAbsRatio 1 1 2
  let v := Y.columnAbsRatio 2 2 0
  let z := Y.columnAbsRatio 2 2 1
  let h := Y.columnAbsRatio 2 2 2
  let V := Y.columnTotalRatio 1 1
  let W := Y.columnTotalRatio 2 2
  let B := X ^ s + Z ^ s + z ^ s + (if isT then -1 else 1) * h ^ s
  let Q := Y.shortCornerSize isT
  have hs : 1 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hs2 : s ≤ 2 := by dsimp only [s]; linarith only [hp3]
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hm : 0 < m := Y.input_pos 2
  have hb : 0 < b := Y.input_pos 1
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨(Y.input_pos 0).le, Y.input_le_one 0⟩
  have hRpos : 0 < R := add_pos hb hm
  have hR' : R ∈ Set.Ioc (0 : ℝ) (4 / 25) := ⟨hRpos, hR⟩
  have hsum : 1 < a + R := by
    simpa only [a, R, b, m, inputSizeSum, add_assoc] using Y.input_sum_gt_one
  have hk' := sharpReciprocal_low_charge_ratio hp hp3
  have hk : k ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [k]; linarith only [hk'.1], hk'.2.le⟩
  have hd1 := Y.column_head_domains hp 1 1 false hw1 hD (by simp)
  have hd2 := Y.column_head_domains hp 2 2 isT hw2 hkind hhead
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := hd1.2.2.1 0
  have hX : 0 ≤ X := (hd1.2.2.1 1).1
  have hZ : 0 ≤ Z := (hd1.2.2.1 2).1
  have hv : v ∈ Set.Icc (0 : ℝ) 1 := hd2.2.2.1 0
  have hz : 0 ≤ z := (hd2.2.2.1 1).1
  have hh : 0 ≤ h := (hd2.2.2.1 2).1
  have hV : 0 ≤ V := hd1.2.1
  have hW : 0 ≤ W := hd2.2.1
  have hT : isT = true → W ≤ 1 ∧ h ≤ z := by
    intro ht
    exact ⟨(hd2.2.2.2 ht).1, (hd2.2.2.2 ht).2 1⟩
  have hB : 0 ≤ B := by
    cases he : isT
    · simp only [B, he, Bool.false_eq_true, ↓reduceIte, one_mul]
      exact add_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg hX s)
        (Real.rpow_nonneg hZ s)) (Real.rpow_nonneg hz s)) (Real.rpow_nonneg hh s)
    · have hhz := (hT he).2
      have hpow := Real.rpow_le_rpow hh hhz hs0.le
      simp only [B, he, ↓reduceIte, neg_one_mul]
      linarith only [hpow, Real.rpow_nonneg hX s, Real.rpow_nonneg hZ s]
  have hQ : 0 ≤ Q := Real.rpow_nonneg hB _
  have hbudget : Q ^ s = B := by
    change (B ^ (1 / s)) ^ s = B
    rw [← Real.rpow_mul hB, one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hlen1 := Y.column_head_lengths hp 1 1 false hw1 hD (by simp)
  have hlen2 := Y.column_head_lengths hp 2 2 isT hw2 hkind hhead
  have hP1a : lpNorm p (stationarityPair Y.inputs 1) = a * u + m * Z := by
    have ht := hlen1.2
    change lpNorm p (stationarityPair Y.inputs 1) = m * Z + a * u at ht
    linarith only [ht]
  have hP1b : lpNorm p (stationarityPair Y.inputs 1) = V + b * X := by
    simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using hlen1.1
  have hP2a : lpNorm p (stationarityPair Y.inputs 2) = a * v + b * z := hlen2.2
  have hP2b : lpNorm p (stationarityPair Y.inputs 2) =
      W + (if isT then -1 else 1) * m * h := hlen2.1
  have hpair := (Y.one_add_input_lt_complementary_pairs hp 0).le
  change 1 + a ≤ lpNorm p (stationarityPair Y.inputs 1) +
    lpNorm p (stationarityPair Y.inputs 2) at hpair
  have hpair1 : 1 + a ≤ a * u + m * Z + a * v + b * z := by
    rw [hP1a, hP2a] at hpair
    linarith only [hpair]
  have hpair2 : 1 + a ≤ V + b * X + W + (if isT then -1 else 1) * m * h := by
    rw [hP1b, hP2b] at hpair
    linarith only [hpair]
  have hcross : isT = true → 1 + a ≤ a * u + m * Z + W - m * h := by
    intro ht
    rw [hP1a, hP2b, ht] at hpair
    simp only [↓reduceIte, neg_one_mul] at hpair
    linarith only [hpair]
  have hang1 : k * V ^ s + u ^ s + X ^ s + Z ^ s = 1 + k := by
    have hh := Y.column_head_angular hp 1 1 false hw1 hD (by simp)
    simp only [Fin.sum_univ_three, Bool.false_eq_true, ↓reduceIte, sub_zero] at hh
    change k * V ^ s + (u ^ s + X ^ s + Z ^ s) = 1 + k at hh
    linarith only [hh]
  have hang2 : k * W ^ s + v ^ s + z ^ s + (if isT then -1 else 1) * h ^ s = 1 + k := by
    have hh := Y.column_head_angular hp 2 2 isT hw2 hkind hhead
    simp only [Fin.sum_univ_three] at hh
    change k * W ^ s + (v ^ s + z ^ s + h ^ s) -
      (if isT then 2 * h ^ s else 0) = 1 + k at hh
    cases isT <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, neg_one_mul] at hh ⊢ <;>
      linarith only [hh]
  have hbase := corner_short_column_bounds isT hs ha hb.le hm hk hu hv hV hW hX hZ hz hh hQ
    hpair1 hpair2 hcross hT hang1 hang2 hbudget
  let c := (283 / 200 : ℝ) * s
  have hc : c ∈ Set.Icc (0 : ℝ) (283 / 100) := by
    dsimp only [c]
    constructor <;> nlinarith only [hs0, hs2]
  have hco : s * (2 : ℝ) ^ (1 - 1 / s) ≤ c := by
    have ht := mul_le_mul_of_nonneg_left (mixed_corner_two_power_upper hs hs2) hs0.le
    dsimp only [c]
    nlinarith only [ht]
  have hangular : a * Q ^ (s - 1) ≤ c * R :=
    hbase.2.trans (mul_le_mul_of_nonneg_right hco hRpos.le)
  have hboot := mixed_corner_bootstrap hs hs2 hR' ⟨by linarith only [hsum], ha.2⟩ hQ hc
    hbase.1 hangular
  have hupper := mixed_corner_power_upper hs hboot.1.le hRpos.le hQ hc.1 hangular
  have hsmall := mixed_corner_power_lt_length hs hs2 hR' hc
  have hsp : s + 1 = p := by dsimp only [s]; ring
  have hsm : s - 1 = p - 2 := by dsimp only [s]; ring
  change (23 / 25 : ℝ) < a ∧ 0 ≤ Q ∧ Q < 1 / 2 ∧ 1 - a ≤ R * Q ∧
    a * Q ^ (p - 2) ≤ c * R ∧ Q ^ p ≤ (c * R / (23 / 25 : ℝ)) ^ (p / (p - 2)) ∧ Q ^ p < R
  rw [hsp, hsm] at hupper hsmall
  rw [hsm] at hangular
  exact ⟨hboot.1, hQ, hboot.2, hbase.1, hangular, hupper, hupper.trans_lt hsmall⟩

end HlawkaSchatten.AboveExponent
