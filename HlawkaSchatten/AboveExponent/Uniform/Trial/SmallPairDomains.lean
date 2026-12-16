/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.SmallPairDomain
public import HlawkaSchatten.AboveExponent.Uniform.Trial.PairPowerRows
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTwo
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTwo
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoQpow
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoQdomain
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoBQ
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpQpow
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpQdomain
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpBQ

/-! The actual small-pair domains and strict power cap use their literal same-row certificates. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem lower_row_small_pair_domain {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hr0 : 0 ≤ r) (hrb : r ≤ analysisValue Rows.loB x) :
    SmallPairDomain (analysisValue Rows.loP x) r ∧ analysisValue MainRows.loQHi x < 1 / 25 := by
  have hp : 0 < analysisValue Rows.loP x := by
    rw [lower_row_exponent x]
    linarith only [hx.1]
  have hpoint := lower_row_pair_q_enclosures hx
  have hk := Certificates.Power.LoTwo.enclosure hx
  rw [authoredPower_value_eq .loTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.loP x) ≤ analysisValue MainRows.loKappaHi x := by
    simpa only [MainRows.loKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hguard := Certificates.Main.LoQdomain.positive hx
  have hq := Certificates.Main.LoBQ.positive hx
  have hpow := Certificates.Main.LoQpow.positive hx
  simp only [mainCoefficients, analysisValue_subtract, analysisValue_multiply, value_singleton] at hguard hq hpow
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hguard hq hpow
  have hguard' : analysisValue MainRows.loKappaHi x * analysisValue Rows.loB x < 3 / 10 := by
    linarith only [hguard]
  have hq' : (3 / 10 : ℝ) < (61 / 200) * analysisValue (lowerCoefficients .loBQ) x := by
    nlinarith only [hq]
  exact ⟨small_pair_domain_of_bounds hp hr0 hrb hk' hguard' hpoint.base_lower hq',
    by linarith only [hpow]⟩

theorem upper_row_small_pair_domain {x r : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hr0 : 0 ≤ r) (hrb : r ≤ analysisValue Rows.upB x) :
    SmallPairDomain (analysisValue Rows.upP x) r ∧ analysisValue MainRows.upQHi x < 1 / 25 := by
  have hp : 0 < analysisValue Rows.upP x := by
    rw [upper_row_exponent x]
    linarith only [hx.1]
  have hpoint := upper_row_pair_q_enclosures hx
  have hk := Certificates.Power.UpTwo.enclosure hx
  rw [authoredPower_value_eq .upTwo x] at hk
  have hk' : (2 : ℝ) ^ (1 / analysisValue Rows.upP x) ≤ analysisValue MainRows.upKappaHi x := by
    simpa only [MainRows.upKappaHi, upperCoefficients, analysisValue_scale,
      authoredPowerBase, authoredPowerExponent] using hk.2
  have hguard := Certificates.Main.UpQdomain.positive hx
  have hq := Certificates.Main.UpBQ.positive hx
  have hpow := Certificates.Main.UpQpow.positive hx
  simp only [mainCoefficients, analysisValue_subtract, analysisValue_multiply, value_singleton] at hguard hq hpow
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at hguard hq hpow
  have hguard' : analysisValue MainRows.upKappaHi x * analysisValue Rows.upB x < 3 / 10 := by
    linarith only [hguard]
  have hq' : (3 / 10 : ℝ) < (61 / 200) * analysisValue (lowerCoefficients .upBQ) x := by
    nlinarith only [hq]
  exact ⟨small_pair_domain_of_bounds hp hr0 hrb hk' hguard' hpoint.base_lower hq',
    by linarith only [hpow]⟩

end HlawkaSchatten.AboveExponent.Uniform
