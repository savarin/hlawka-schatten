/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ActualCornerRowDeficit
public import HlawkaSchatten.AboveExponent.Calculus.CornerRowPowers
public import HlawkaSchatten.AboveExponent.Calculus.MixedCornerErrorRatio

/-!
# The original necessary inequality at the actual long negative column

The two short unit rows and the long-column angular budget retain the
same own lengths and pair heads throughout.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The actual long D column pays the original corner inequality(4), with no row or pair oracle. -/
theorem SharpTriple.actual_corner_negative_long {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (Y : SharpTriple p) (isT : Bool)
    (hw : ∀ i : Fin 3, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1)
    (hkind : if isT then Y.IsTColumn 2 2 else Y.IsDColumn 2 2)
    (hhead : isT = true → stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (hR : lpNorm p (Y.inputs 1) + lpNorm p (Y.inputs 2) ≤ (4 / 25 : ℝ)) :
    let s := p - 1
    let k := sharpReciprocal p / (2 - sharpReciprocal p)
    let R := lpNorm p (Y.inputs 1) + lpNorm p (Y.inputs 2)
    let E := Y.shortCornerSize isT ^ p
    let W := E / (1 - E)
    1 + (1 - W) ^ (s / p) * (1 + k * (2 : ℝ) ^ (1 - s) * R ^ s) ≤ 1 + k := by
  let s := p - 1
  let k := sharpReciprocal p / (2 - sharpReciprocal p)
  let a := lpNorm p (Y.inputs 0)
  let b := lpNorm p (Y.inputs 1)
  let m := lpNorm p (Y.inputs 2)
  let R := b + m
  let Q := Y.shortCornerSize isT
  let E := Q ^ p
  let W := E / (1 - E)
  let V := Y.columnTotalRatio 0 0
  let t := Y.columnAbsRatio 0 0 0
  let y := Y.columnAbsRatio 0 0 1
  let l := Y.columnAbsRatio 0 0 2
  let P := lpNorm p (stationarityPair Y.inputs 0)
  let c := (283 / 200 : ℝ) * s
  have hs : 1 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hs2 : s ≤ 2 := by dsimp only [s]; linarith only [hp3]
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsp : s ≤ p := by dsimp only [s]; linarith
  have hRpos : 0 < R := add_pos (Y.input_pos 1) (Y.input_pos 2)
  have hc : c ∈ Set.Icc (0 : ℝ) (283 / 100) := by dsimp only [c]; constructor <;> nlinarith only [hs0, hs2]
  obtain ⟨ha92, hQ, hQhalf, hlen, hang, hupper, hER⟩ :=
    Y.actual_short_corner_bootstrap hp hp3 isT (hw 1) (hw 2) hD1 hkind hhead hR
  have hupper' : E ≤ (c * R / (23 / 25 : ℝ)) ^ ((s + 1) / (s - 1)) := by
    convert! hupper using 1 <;> congr 1 <;> dsimp only [s, c, R, b, m] <;> ring
  have hW := mixed_corner_error_fraction_lt_length hs hs2 ⟨hRpos, hR⟩ hc
    (Real.rpow_nonneg hQ p) hupper'
  have hW' : W ∈ Set.Icc (0 : ℝ) 1 := ⟨hW.1, by linarith only [hW.2, hR]⟩
  have h0 := Y.column_head_domains hp 0 0 false (hw 0) hD0 (by simp)
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := h0.2.2.1 1
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := h0.2.2.1 2
  have hdef := Y.actual_corner_row_deficit hp hp3 false isT hw hD0 (by simp) hD1 hkind hhead hR
  have hpowers := corner_row_lower_power hp0 hs0 hsp hy hl hW' hdef
  have hlength := Y.column_head_lengths hp 0 0 false (hw 0) hD0 (by simp)
  have hP : P = V + a * t := by
    simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using hlength.1
  have hP' : P = b * y + m * l := hlength.2
  let B := (1 - W) ^ (s / p)
  let L := (1 - W) ^ (1 / p)
  have hL : 0 ≤ L := Real.rpow_nonneg (sub_nonneg.mpr hW'.2) _
  have hpair : R * L ≤ P := by
    have h1 := mul_le_mul_of_nonneg_left hpowers.1 (Y.input_pos 1).le
    have h2 := mul_le_mul_of_nonneg_left hpowers.2.1 (Y.input_pos 2).le
    dsimp only [R, b, m, L] at *
    nlinarith only [h1, h2, hP']
  have hpairPower := Real.rpow_le_rpow (mul_nonneg hRpos.le hL) hpair hs0.le
  have hLp : L ^ s = B := by
    dsimp only [L, B]
    rw [← Real.rpow_mul (sub_nonneg.mpr hW'.2)]
    congr 1
    ring
  rw [Real.mul_rpow hRpos.le hL, hLp] at hpairPower
  have hk' := sharpReciprocal_low_charge_ratio hp hp3
  have hk : k ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [k]; linarith only [hk'.1], hk'.2.le⟩
  have hconv := corner_negative_angular_lower hs.le h0.2.1 (h0.2.2.1 0).1
    ⟨(Y.input_pos 0).le, Y.input_le_one 0⟩ hk
  rw [← hP] at hconv
  have hco : 0 ≤ k * (2 : ℝ) ^ (1 - s) :=
    mul_nonneg hk.1 (Real.rpow_pos_of_pos (by norm_num) _).le
  have hpaid := mul_le_mul_of_nonneg_left hpairPower hco
  have hangular := Y.column_head_angular hp 0 0 false (hw 0) hD0 (by simp)
  simp only [Fin.sum_univ_three, Bool.false_eq_true, ↓reduceIte, sub_zero] at hangular
  change k * V ^ s + (t ^ s + y ^ s + l ^ s) = 1 + k at hangular
  change 1 + B * (1 + k * (2 : ℝ) ^ (1 - s) * R ^ s) ≤ 1 + k
  nlinarith only [hconv, hpaid, hangular, hpowers.2.2]

end HlawkaSchatten.AboveExponent
