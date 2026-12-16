/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowDeltaBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.BracketedTrial
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SignedReference
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoSign
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpSign

/-! The literal sign tests pay the alignment reserve at the same bracketed root. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem scalar_alignment_reserve_of_delta {p r : ℝ}
    (h : scalarTrialDelta p * (1 + 2 * r) < 2 * scalarTrialParameter r) :
    1 + 2 * r < 3 * scalarReferenceA p * scalarTrialParameter r := by
  have hg : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  have hc : (1 + 2 * r) * (3 : ℝ) ^ (1 / p) < 3 * scalarTrialParameter r := by
    dsimp only [scalarTrialDelta] at h
    nlinarith only [h]
  have hd := (lt_div_iff₀ hg).mpr hc
  rw [scalarReferenceA_inverse]
  convert hd using 1 <;> ring

theorem lower_trial_alignment_reserve {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x)
      (analysisValue Rows.loB x)) :
    1 + 2 * d.root < 3 * scalarReferenceA (analysisValue Rows.loP x) *
      scalarTrialParameter d.root := by
  have hsign := Certificates.Main.LoSign.positive hx
  simp only [mainCoefficients, MainRows.loHPlus, analysisValue_subtract,
    analysisValue_multiply, analysisValue_add, value_singleton] at hsign
  norm_num only [Rat.cast_ofNat, Rat.cast_one] at hsign
  rw [(lower_row_parameter_bounds x).1] at hsign
  have hdelta := (lower_row_delta_enclosure hx).2
  have hdelta0 : 0 < scalarTrialDelta (analysisValue Rows.loP x) := by
    dsimp only [scalarTrialDelta]
    positivity
  have hh0 : 0 ≤ 1 + 2 * d.root := by linarith only [d.root_pos]
  have hh : 1 + 2 * d.root ≤ 1 + 2 * analysisValue Rows.loB x := by
    linarith only [d.root_upper]
  have hprod := mul_le_mul hdelta hh hh0 (hdelta0.le.trans hdelta)
  apply scalar_alignment_reserve_of_delta
  dsimp only [scalarTrialParameter]
  nlinarith only [hsign, hprod, d.root_upper]

theorem upper_trial_alignment_reserve {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x)
      (analysisValue Rows.upB x)) :
    1 + 2 * d.root < 3 * scalarReferenceA (analysisValue Rows.upP x) *
      scalarTrialParameter d.root := by
  have hsign := Certificates.Main.UpSign.positive hx
  simp only [mainCoefficients, MainRows.upHPlus, analysisValue_subtract,
    analysisValue_multiply, analysisValue_add, value_singleton] at hsign
  norm_num only [Rat.cast_ofNat, Rat.cast_one] at hsign
  rw [(upper_row_parameter_bounds x).1] at hsign
  have hdelta := (upper_row_delta_enclosure hx).2
  have hdelta0 : 0 < scalarTrialDelta (analysisValue Rows.upP x) := by
    dsimp only [scalarTrialDelta]
    positivity
  have hh0 : 0 ≤ 1 + 2 * d.root := by linarith only [d.root_pos]
  have hh : 1 + 2 * d.root ≤ 1 + 2 * analysisValue Rows.upB x := by
    linarith only [d.root_upper]
  have hprod := mul_le_mul hdelta hh hh0 (hdelta0.le.trans hdelta)
  apply scalar_alignment_reserve_of_delta
  dsimp only [scalarTrialParameter]
  nlinarith only [hsign, hprod, d.root_upper]

end HlawkaSchatten.AboveExponent.Uniform
