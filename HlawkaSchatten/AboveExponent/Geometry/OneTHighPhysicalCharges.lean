/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.TrialCurve
public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherChargeSoundness

/-!
# Actual physical charges on the original six high one-T slabs

The reciprocal curve, charge powers, gap lower bounds and all closed
slab joins are discharged. The table parameters are the original six rows.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Checks.HighFinal

/-- The original six closed high one-T slabs cover every exponent from3 through17/4. -/
theorem oneT_high_row_cover {p : ℝ} (hp3 : 3 ≤ p) (hp4 : p ≤ 17 / 4) :
    ∃ row : Fin 6, (oneTHighLower row : ℝ) ≤ p - 1 ∧ p - 1 ≤ ((parameterAt row).U : ℝ) := by
  by_cases h0 : p - 1 ≤ 51 / 25
  · refine ⟨0, ?_, ?_⟩ <;> norm_num [oneTHighLower, parameterAt, parameters]
    all_goals linarith only [hp3, h0]
  by_cases h1 : p - 1 ≤ 21 / 10
  · refine ⟨1, ?_, ?_⟩ <;> norm_num [oneTHighLower, parameterAt, parameters]
    all_goals linarith only [h0, h1]
  by_cases h2 : p - 1 ≤ 11 / 5
  · refine ⟨2, ?_, ?_⟩ <;> norm_num [oneTHighLower, parameterAt, parameters]
    all_goals linarith only [h1, h2]
  by_cases h3 : p - 1 ≤ 12 / 5
  · refine ⟨3, ?_, ?_⟩ <;> norm_num [oneTHighLower, parameterAt, parameters]
    all_goals linarith only [h2, h3]
  by_cases h4 : p - 1 ≤ 13 / 5
  · refine ⟨4, ?_, ?_⟩ <;> norm_num [oneTHighLower, parameterAt, parameters]
    all_goals linarith only [h3, h4]
  refine ⟨5, ?_, ?_⟩ <;> norm_num [oneTHighLower, parameterAt, parameters]
  all_goals linarith only [h4, hp4]

/-- The same actual sharp reciprocal has the original row's L upper and angular-gap lower. -/
theorem oneT_high_physical_charge_bounds {p : ℝ} (hp : criticalExponent < p)
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17 / 4) (row : Fin 6)
    (hlo : (oneTHighLower row : ℝ) ≤ p - 1) (hhi : p - 1 ≤ ((parameterAt row).U : ℝ)) :
    let ell := sharpReciprocal p
    let q := p / (p - 1)
    ell ^ q ≤ ((parameterAt row).L : ℝ) ∧
      ((parameterAt row).D : ℝ) ≤ (2 - ell) ^ q + ell ^ q - 2 := by
  let ell := sharpReciprocal p
  let s := p - 1
  let P := parameterAt row
  have hs : 0 < s := by dsimp only [s]; linarith only [hp3]
  have hell := sharpReciprocal_pos_and_lt_one hp
  have hcurve := sharpReciprocal_le_upperCurve hp hp4
  have hE := oneT_high_curve_bound row hlo
  have hellE : ell ≤ (oneTHighReciprocal row : ℝ) := hcurve.trans hE
  have hE1 : (oneTHighReciprocal row : ℝ) ≤ 1 := by
    fin_cases row <;> norm_num [oneTHighReciprocal]
  have hq : p / (p - 1) = 1 + 1 / s := by
    dsimp only [s] at hs ⊢
    field_simp [hs.ne']
    ring
  dsimp only
  rw [hq]
  constructor
  · by_cases hrow : row.val < 5
    · exact (charge_power_le_endpoint hs hhi hell.1.le hellE hE1).trans (charge_upper_row row hrow)
    · have heq : row = 5 := Fin.ext (by omega)
      subst row
      change ell ^ (1 + 1 / s) ≤ ((parameterAt 5).L : ℝ)
      norm_num [parameterAt, parameters]
      by_cases hsplit : s ≤ 14 / 5
      · have hbound : ell ≤ (383 / 500 : ℝ) := by norm_num [oneTHighReciprocal] at hellE; exact hellE
        simpa only [one_div, ell] using
          (charge_power_le_endpoint hs hsplit hell.1.le hbound (by norm_num)).trans charge_upper_tail.1
      · have ht : (14 / 5 : ℝ) ≤ p - 1 := (lt_of_not_ge hsplit).le
        have hbound : ell ≤ (723 / 1000 : ℝ) := hcurve.trans (oneT_high_curve_tail ht)
        have hstop : s ≤ (13 / 4 : ℝ) := by dsimp only [s]; linarith only [hp4]
        simpa only [one_div, ell] using
          (charge_power_le_endpoint hs hstop hell.1.le hbound (by norm_num)).trans charge_upper_tail.2
  · exact (charge_gap_row row).trans
      (charge_gap_ge_endpoint hs hhi ⟨hell.1.le, hell.2.le⟩ hellE hE1)

end HlawkaSchatten.AboveExponent
