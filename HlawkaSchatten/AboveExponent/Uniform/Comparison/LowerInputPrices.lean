/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PriceTransport
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerPriceFormulas
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SelectedCoefficientBounds
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowReferenceBounds
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoLongcd
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoLongco
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoShortcd
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.LoShortco

/-! The same chosen trial pays both actual input coordinate prices at both length endpoints. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

structure InputCoordinatePrices (p A u t k n md mo : ℝ) : Prop where
  diagonal : md / u ≤ (A * k / n) * (t * u) ^ (p - 2)
  off_diagonal : mo / u ≤ (A * k / n) * u ^ (p - 2)

theorem lower_trial_input_coordinate_prices {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x)) :
    InputCoordinatePrices (analysisValue Rows.loP x) (2 - d.multiplier)
        (scalarReferenceU (analysisValue Rows.loP x) d.root) (scalarTrialParameter d.root)
        (analysisValue MainRows.loLongK x) 1 (analysisValue MainRows.loMD x) (analysisValue MainRows.loMO x) ∧
      InputCoordinatePrices (analysisValue Rows.loP x) (2 - d.multiplier)
        (scalarReferenceU (analysisValue Rows.loP x) d.root) (scalarTrialParameter d.root)
        (analysisValue MainRows.loShortK x) (19 / 50)
        (analysisValue MainRows.loMD x) (analysisValue MainRows.loMO x) := by
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hpos := scalarTrial_positive (p := analysisValue Rows.loP x) d.root_pos.le hr15
  have hu : 0 < scalarReferenceU (analysisValue Rows.loP x) d.root := Real.rpow_pos_of_pos hpos.2.1 _
  have ht := hpos.1.le
  have hA : 0 ≤ 2 - d.multiplier := by linarith only [d.multiplier_lt_one]
  have hcoef := (lower_trial_coefficient_bounds hx d).1
  have href := lower_row_reference_bounds hx d.lower_root.le d.root_upper.le
  have hparam := lower_row_parameter_bounds x
  have hcap := (lower_row_bracket_domain hx).2.2
  have htl : 0 < analysisValue Rows.loTL x := by rw [hparam.1]; linarith only [hcap]
  have hTlo : 0 ≤ analysisValue MainRows.loTLo x := (lower_row_T_proposals_positive hx).1.le
  have hT := (lower_row_endpoint_power_enclosures hx).t_high_upper
  have hJ : 0 < analysisValue MainRows.loJ x := by
    rw [(lower_row_coefficient_formulas x).2.2.1]
    have hparamUpper := (scalarTrial_parameter_bracket d.lower_root.le d.root_upper.le).2
    have he : (analysisValue Rows.loP x - 1) ≥ 0 := by rw [lower_row_exponent x]; linarith only [hx.1]
    have hactual := Real.rpow_le_rpow hpos.1.le hparamUpper he
    have hh : 0 < analysisValue MainRows.loTHi x :=
      (Real.rpow_pos_of_pos hpos.1 (analysisValue Rows.loP x - 1)).trans_le (hactual.trans hT)
    linarith only [hh]
  have hprice (n k : ℝ) (hn : 0 < n) (hk : 0 ≤ k)
      (hd : analysisValue MainRows.loMD x * n * analysisValue MainRows.loJ x *
        analysisValue Rows.loTL x < analysisValue MainRows.loG x * analysisValue MainRows.loTLo x * k)
      (ho : analysisValue MainRows.loMO x * n * analysisValue MainRows.loJ x < analysisValue MainRows.loG x * k) :
      InputCoordinatePrices (analysisValue Rows.loP x) (2 - d.multiplier)
        (scalarReferenceU (analysisValue Rows.loP x) d.root) (scalarTrialParameter d.root)
        k n (analysisValue MainRows.loMD x) (analysisValue MainRows.loMO x) := by
    have hd' : analysisValue MainRows.loMD x * n * analysisValue MainRows.loJ x <
        analysisValue MainRows.loG x * k * (analysisValue MainRows.loTLo x / analysisValue Rows.loTL x) := by
      rw [show analysisValue MainRows.loG x * k *
        (analysisValue MainRows.loTLo x / analysisValue Rows.loTL x) =
        (analysisValue MainRows.loG x * k * analysisValue MainRows.loTLo x) / analysisValue Rows.loTL x by ring]
      apply (lt_div_iff₀ htl).mpr
      nlinarith only [hd]
    refine ⟨input_coordinate_price hu ht hA (div_nonneg hTlo htl.le) hJ hk hn
      hcoef href.parameter_beta hd', ?_⟩
    have h := input_coordinate_price (p := analysisValue Rows.loP x) (t := (1 : ℝ))
      hu (by norm_num) hA (by norm_num : (0 : ℝ) ≤ 1) hJ hk hn hcoef
      (by simp) (by simpa only [mul_one] using ho)
    simpa only [one_mul] using h
  have hkLong : 0 ≤ analysisValue MainRows.loLongK x := by
    simp only [MainRows.loLongK, analysisValue_add, analysisValue_subtract, analysisValue_multiply, value_singleton]
    norm_num
    have hp := lower_row_exponent x
    have hpL : (5419 / 2000 : ℝ) ≤ analysisValue Rows.loP x := by rw [hp]; linarith only [hx.1]
    nlinarith only [hpL]
  have hkShort : 0 ≤ analysisValue MainRows.loShortK x := by norm_num [MainRows.loShortK, analysisValue]
  have hfml := lower_row_price_formulas x
  have hdL := Certificates.Main.LoLongcd.positive hx
  have hoL := Certificates.Main.LoLongco.positive hx
  have hdN := Certificates.Main.LoShortcd.positive hx
  have hoN := Certificates.Main.LoShortco.positive hx
  rw [hfml.1] at hdL
  rw [hfml.2.1] at hoL
  rw [hfml.2.2.1] at hdN
  rw [hfml.2.2.2] at hoN
  exact ⟨hprice 1 _ (by norm_num) hkLong (by nlinarith only [hdL]) (by nlinarith only [hoL]),
    hprice (19 / 50) _ (by norm_num) hkShort (by nlinarith only [hdN]) (by nlinarith only [hoN])⟩

end HlawkaSchatten.AboveExponent.Uniform
