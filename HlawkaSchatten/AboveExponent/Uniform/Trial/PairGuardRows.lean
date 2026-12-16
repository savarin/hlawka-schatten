/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.PairGuardBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SmallPairDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SelectedCoefficientBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairPowerBounds
public import HlawkaSchatten.AboveExponent.Comparison.LargePairForwardPositive
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoGuard
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpGuard

/-! Both literal rows discharge every original large-pair chart guard at the same chosen trial. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

structure LargePairGuardData (p r : ℝ) : Prop where
  distance : 0 < largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10)
  power : 2 * r ^ (p - 1) ≤ (2 : ℝ) ^ (1 / p) * scalarReferenceC p r * (3 / 10 : ℝ) ^ (p - 1)
  log : largePairL p r ((2 : ℝ) ^ (1 / p)) (3 / 10) ≤ 11 * (p - 2) / 20
  forward : ∀ T ∈ Icc (3 / 10 : ℝ) (7 / 10), 0 < largePairH p r (scalarReferenceC p r) T

theorem lower_trial_large_pair_guards {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x)) :
    LargePairGuardData (analysisValue Rows.loP x) d.root := by
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.loP x := by
    rw [lower_row_exponent x]
    linarith only [hx.1]
  have hpU : analysisValue Rows.loP x ≤ (17 / 4 : ℝ) := by
    rw [lower_row_exponent x]
    linarith only [hx.2]
  have hp : 2 < analysisValue Rows.loP x := by linarith only [hpL]
  have hbcap : analysisValue Rows.loB x ≤ (33 / 250 : ℝ) := by
    linarith only [(lower_row_bracket_domain hx).2.2]
  have hrcap := d.root_upper.le.trans hbcap
  have hr15 : d.root < (3 / 20 : ℝ) := by linarith only [hrcap]
  have hsmall := lower_row_small_pair_domain hx d.root_pos.le d.root_upper.le
  have hpoint := lower_row_pair_q_enclosures hx
  have hcf := lower_row_coefficient_bounds hx d.lower_root.le d.root_upper.le
  have hCpower := (scalarCPower_le_referenceC (show 2 ≤ analysisValue Rows.loP x by
    linarith only [hp]) d.root_pos.le hr15.le).1
  have hC : (499 / 500 : ℝ) ≤ scalarReferenceC (analysisValue Rows.loP x) d.root :=
    hcf.1.le.trans (hcf.2.1.trans hCpower)
  have hpower := pair_reference_power_guard hp d.root_pos hrcap hC
  have hk := Certificates.Power.LoTwo.enclosure hx
  rw [authoredPower_value_eq .loTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.loP x) ≤ analysisValue MainRows.loKappaHi x := by
    simpa only [MainRows.loKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hcap := Certificates.Main.LoQdomain.positive hx
  have hguard := Certificates.Main.LoGuard.positive hx
  simp only [mainCoefficients, Rows.loBeta, analysisValue_subtract, analysisValue_multiply,
    value_singleton] at hcap hguard
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hcap hguard
  have hcap' : analysisValue MainRows.loKappaHi x * analysisValue Rows.loB x < 3 / 10 := by
    linarith only [hcap]
  have hguard' : analysisValue MainRows.loKappaHi x * analysisValue Rows.loB x ≤
      (11 / 20 : ℝ) * (analysisValue Rows.loP x - 2) *
        (1 - analysisValue MainRows.loQHi x) *
        (3 / 10 - analysisValue MainRows.loKappaHi x * analysisValue Rows.loB x) := by
    nlinarith only [hguard]
  have hlog := pair_Q_log_guard hp d.root_pos.le d.root_upper.le hk' hpoint.power_upper
    (by
      have h := hsmall.2
      change analysisValue (upperCoefficients .loQ) x < 1 / 25 at h
      linarith only [h]) hcap' hguard'
  refine ⟨hlog.1, hpower, hlog.2, ?_⟩
  intro T hT
  exact (largePair_angular_forward hpL hpU d.root_pos.le hr15
    (show scalarReferenceC (analysisValue Rows.loP x) d.root =
      (1 + 2 * d.root ^ analysisValue Rows.loP x) ^ (-1 / analysisValue Rows.loP x) by rfl)
    rfl hlog.1 hlog.2 hT.1 hT.2).1

theorem upper_trial_large_pair_guards {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    LargePairGuardData (analysisValue Rows.upP x) d.root := by
  have hpL : (27 / 10 : ℝ) ≤ analysisValue Rows.upP x := by
    rw [upper_row_exponent x]
    linarith only [hx.1]
  have hpU : analysisValue Rows.upP x ≤ (17 / 4 : ℝ) := by
    rw [upper_row_exponent x]
    linarith only [hx.2]
  have hp : 2 < analysisValue Rows.upP x := by linarith only [hpL]
  have hbcap : analysisValue Rows.upB x ≤ (33 / 250 : ℝ) := by
    linarith only [(upper_row_bracket_domain hx).2.2]
  have hrcap := d.root_upper.le.trans hbcap
  have hr15 : d.root < (3 / 20 : ℝ) := by linarith only [hrcap]
  have hsmall := upper_row_small_pair_domain hx d.root_pos.le d.root_upper.le
  have hpoint := upper_row_pair_q_enclosures hx
  have hcf := upper_row_coefficient_bounds hx d.lower_root.le d.root_upper.le
  have hCpower := (scalarCPower_le_referenceC (show 2 ≤ analysisValue Rows.upP x by
    linarith only [hp]) d.root_pos.le hr15.le).1
  have hC : (499 / 500 : ℝ) ≤ scalarReferenceC (analysisValue Rows.upP x) d.root :=
    hcf.1.le.trans (hcf.2.1.trans hCpower)
  have hpower := pair_reference_power_guard hp d.root_pos hrcap hC
  have hk := Certificates.Power.UpTwo.enclosure hx
  rw [authoredPower_value_eq .upTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.upP x) ≤ analysisValue MainRows.upKappaHi x := by
    simpa only [MainRows.upKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hcap := Certificates.Main.UpQdomain.positive hx
  have hguard := Certificates.Main.UpGuard.positive hx
  simp only [mainCoefficients, Rows.upBeta, analysisValue_subtract, analysisValue_multiply,
    value_singleton] at hcap hguard
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hcap hguard
  have hcap' : analysisValue MainRows.upKappaHi x * analysisValue Rows.upB x < 3 / 10 := by
    linarith only [hcap]
  have hguard' : analysisValue MainRows.upKappaHi x * analysisValue Rows.upB x ≤
      (11 / 20 : ℝ) * (analysisValue Rows.upP x - 2) *
        (1 - analysisValue MainRows.upQHi x) *
        (3 / 10 - analysisValue MainRows.upKappaHi x * analysisValue Rows.upB x) := by
    nlinarith only [hguard]
  have hlog := pair_Q_log_guard hp d.root_pos.le d.root_upper.le hk' hpoint.power_upper
    (by
      have h := hsmall.2
      change analysisValue (upperCoefficients .upQ) x < 1 / 25 at h
      linarith only [h]) hcap' hguard'
  refine ⟨hlog.1, hpower, hlog.2, ?_⟩
  intro T hT
  exact (largePair_angular_forward hpL hpU d.root_pos.le hr15
    (show scalarReferenceC (analysisValue Rows.upP x) d.root =
      (1 + 2 * d.root ^ analysisValue Rows.upP x) ^ (-1 / analysisValue Rows.upP x) by rfl)
    rfl hlog.1 hlog.2 hT.1 hT.2).1

end HlawkaSchatten.AboveExponent.Uniform
