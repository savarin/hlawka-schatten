/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.EntropyLengthDrift
public import HlawkaSchatten.AboveExponent.Reduction.DriftCurveReserve

/-!
# The original strict length coercivity

The initial cyclic slope pays the lower exponents. The already checked
reciprocal curve and exact chord reserve pay the entire remaining interval.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The actual sharp reciprocal pays the strict scalar coefficient on the entire original interval. -/
theorem sharpReciprocal_drift_coefficient {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) :
    (19 / 69 : ℝ) * (1 / criticalExponent - 1 / p) *
      ((107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)) <
      (1 - sharpReciprocal p) * (1 - (11 / 20) * (1 / criticalExponent - 1 / p)) := by
  let a := criticalExponent
  let h := 1 / a - 1 / p
  let C := (107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)
  let delta := 1 - sharpReciprocal p
  have ha : 0 < a := by dsimp only [a]; linarith only [two_lt_criticalExponent]
  have hp0 : 0 < p := ha.trans hp
  have hh : 0 < h := sub_pos.mpr (one_div_lt_one_div_of_lt ha hp)
  have haLo : (5419 / 2000 : ℝ) < a := criticalExponent_mem_drift_interval.1
  have hC : 0 < C := by dsimp only [C]; linarith only [hp0]
  have hd : 0 < delta := sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2
  have hh1 : h < 1 := by
    have hi : 1 / a < 1 := (div_lt_one ha).mpr (by dsimp only [a]; linarith [two_lt_criticalExponent])
    have hpInv := one_div_pos.mpr hp0
    dsimp only [h]
    linarith only [hi, hpInv]
  have hden : 0 < 1 - (11 / 20 : ℝ) * h := by nlinarith only [hh, hh1]
  change (19 / 69 : ℝ) * h * C < delta * (1 - (11 / 20 : ℝ) * h)
  by_cases hsmall : p ≤ (29 / 10 : ℝ)
  · have haInv : 1 / a < 1 / (5419 / 2000 : ℝ) :=
      one_div_lt_one_div_of_lt (by norm_num) haLo
    have hpInv : 1 / (29 / 10 : ℝ) ≤ 1 / p :=
      (one_div_le_one_div (by norm_num : (0 : ℝ) < 29 / 10) hp0).mpr hsmall
    have hcap : h < (1 / 40 : ℝ) := by
      dsimp only [h]
      norm_num at haInv hpInv ⊢
      linarith only [haInv, hpInv]
    have hCcap : C ≤ (107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + 29 / 10) := by
      dsimp only [C]
      linarith only [hsmall]
    have hstrict : (19 / 69 : ℝ) * C < (549 / 250 : ℝ) * (1 - (11 / 20 : ℝ) * h) := by
      nlinarith only [hcap, hCcap]
    have hslope : (549 / 250 : ℝ) * h < delta := sharpReciprocal_initial_slope_strict hp
    calc
      _ = ((19 / 69 : ℝ) * C) * h := by ring
      _ < ((549 / 250 : ℝ) * (1 - (11 / 20 : ℝ) * h)) * h :=
        mul_lt_mul_of_pos_right hstrict hh
      _ = ((549 / 250 : ℝ) * h) * (1 - (11 / 20 : ℝ) * h) := by ring
      _ < _ := mul_lt_mul_of_pos_right hslope hden
  · have hp29 : (29 / 10 : ℝ) < p := lt_of_not_ge hsmall
    let y := p / (5419 / 2000 : ℝ) - 1
    have hph : p * h ≤ y := by
      have hi : 1 / a ≤ 1 / (5419 / 2000 : ℝ) :=
        ((one_div_le_one_div ha (by norm_num : (0 : ℝ) < 5419 / 2000)).mpr haLo.le)
      have hm := mul_le_mul_of_nonneg_left hi hp0.le
      have he : p * h = p * (1 / a) - 1 := by
        dsimp only [h]
        field_simp [hp0.ne']
        <;> ring
      rw [he]
      dsimp only [y]
      nlinarith only [hm]
    have hfactor : 0 ≤ p - (11 / 20 : ℝ) * y := by dsimp only [y]; linarith only [hp29]
    have hcurve : (19 / 69 : ℝ) * y * C <
        (p - (11 / 20 : ℝ) * y) * (1 - actualReciprocalUpperCurve p) :=
      actualReciprocalUpperCurve_drift_reserve hp29 hp4
    have hactual : 1 - actualReciprocalUpperCurve p ≤ delta := by
      have hl := sharpReciprocal_le_upperCurve hp hp4
      dsimp only [delta]
      linarith only [hl]
    have hm := hcurve.trans_le (mul_le_mul_of_nonneg_left hactual hfactor)
    have hleft : (19 / 69 : ℝ) * (p * h) * C ≤ (19 / 69 : ℝ) * y * C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hph (by norm_num)) hC.le
    have hright : (p - (11 / 20 : ℝ) * y) * delta ≤
        (p - (11 / 20 : ℝ) * (p * h)) * delta :=
      mul_le_mul_of_nonneg_right (by linarith only [hph]) hd.le
    have hall := hleft.trans_lt (hm.trans_le hright)
    have hcancel : p * ((19 / 69 : ℝ) * h * C) < p * (delta * (1 - (11 / 20 : ℝ) * h)) := by
      convert! hall using 1 <;> ring
    exact (mul_lt_mul_iff_right₀ hp0).mp hcancel

/-- Every input has the original strict 19/69 share, without a coordinate-type premise. -/
theorem SharpTriple.length_drift_coercivity {p : ℝ} (hp : criticalExponent < p)
    (hp4 : p ≤ (17 / 4 : ℝ)) (x : SharpTriple p) (i : Fin 3) :
    (19 / 69 : ℝ) *
      (inputSizeSum (lpNorm p) (x.inputs 0) (x.inputs 1) (x.inputs 2) - 1) <
        lpNorm p (x.inputs i) := by
  let h := 1 / criticalExponent - 1 / p
  let C := (107 / 50 : ℝ) + (39 / 40) * ((271 / 100 : ℝ) + p)
  let S := inputSizeSum (lpNorm p) (x.inputs 0) (x.inputs 1) (x.inputs 2) - 1
  let delta := 1 - sharpReciprocal p
  have ha : 0 < criticalExponent := by linarith only [two_lt_criticalExponent]
  have hp0 : 0 < p := ha.trans hp
  have hh : 0 < h := sub_pos.mpr (one_div_lt_one_div_of_lt ha hp)
  have hC : 0 < C := by dsimp only [C]; linarith only [hp0]
  have hS : 0 < S := sub_pos.mpr x.input_sum_gt_one
  have hh1 : h < 1 := by
    have hi : 1 / criticalExponent < 1 := (div_lt_one ha).mpr (by linarith only [two_lt_criticalExponent])
    have hpInv := one_div_pos.mpr hp0
    dsimp only [h]
    linarith only [hi, hpInv]
  have hden : 0 < 1 - (11 / 20 : ℝ) * h := by nlinarith only [hh, hh1]
  have hA1 : delta * S ≤ h * C * lpNorm p (x.inputs i) / (1 - (11 / 20 : ℝ) * h) :=
    x.entropy_length_drift hp hp4 i
  have hpaid := (le_div_iff₀ hden).mp hA1
  have hstrict : (19 / 69 : ℝ) * h * C < delta * (1 - (11 / 20 : ℝ) * h) :=
    sharpReciprocal_drift_coefficient hp hp4
  have hm := mul_lt_mul_of_pos_right hstrict hS
  have hcancel : (h * C) * ((19 / 69 : ℝ) * S) < (h * C) * lpNorm p (x.inputs i) := by
    nlinarith only [hm, hpaid]
  exact (mul_lt_mul_iff_right₀ (mul_pos hh hC)).mp hcancel

end HlawkaSchatten.AboveExponent
