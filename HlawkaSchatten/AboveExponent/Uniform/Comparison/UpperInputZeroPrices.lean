/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PriceTransport
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperRegimes
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.UpperZeroPriceFormulas
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SelectedCoefficientBounds
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpLongcd
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpLongco
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpShortcd
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpShortco

/-! All four upper input zero-endpoint prices are paid at their actual reference coordinates. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

structure InputZeroPrices (p A u t w n md mo : ℝ) : Prop where
  diagonal : md / u ≤ (A * ((p - 1 - w) / p) / n) * (t * u) ^ (p - 2)
  off_diagonal : mo / u ≤ (A * ((p - 1 - w) / p) / n) * u ^ (p - 2)

theorem upper_trial_input_zero_prices {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x)) :
    InputZeroPrices (analysisValue Rows.upP x) (2 - d.multiplier)
        (scalarReferenceU (analysisValue Rows.upP x) d.root) (scalarTrialParameter d.root)
        (analysisValue MainRows.upV x) 1 (analysisValue MainRows.upMD x) (analysisValue MainRows.upMO x) ∧
      InputZeroPrices (analysisValue Rows.upP x) (2 - d.multiplier)
        (scalarReferenceU (analysisValue Rows.upP x) d.root) (scalarTrialParameter d.root)
        (analysisValue MainRows.upV x / (19 / 50)) (19 / 50)
        (analysisValue MainRows.upMD x) (analysisValue MainRows.upMO x) := by
  have hweights := upper_row_input_weight_bounds hx
  have hp3 := hweights.1
  have hp0 : 0 < analysisValue Rows.upP x := by linarith only [hp3]
  have hvU := hweights.2.2.2.1
  have hv1 : analysisValue MainRows.upV x < 1 := by linarith only [hvU]
  have hvN := hweights.2.2.2.2.2
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hpos := scalarTrial_positive (p := analysisValue Rows.upP x) d.root_pos.le hr15
  have hu : 0 < scalarReferenceU (analysisValue Rows.upP x) d.root := Real.rpow_pos_of_pos hpos.2.1 _
  have ht := hpos.1.le
  have hA : 0 ≤ 2 - d.multiplier := by linarith only [d.multiplier_lt_one]
  have hcoef := (upper_trial_coefficient_bounds hx d).1
  have href := upper_row_reference_bounds hx d.lower_root.le d.root_upper.le
  have hparam := upper_row_parameter_bounds x
  have hcap := (upper_row_bracket_domain hx).2.2
  have htl : 0 < analysisValue Rows.upTL x := by rw [hparam.1]; linarith only [hcap]
  have hTlo : 0 ≤ analysisValue MainRows.upTLo x := (upper_row_T_proposals_positive hx).1.le
  have hJ : 0 < analysisValue MainRows.upJ x := by
    rw [(upper_row_coefficient_formulas x).2.2.1]
    have hparamUpper := (scalarTrial_parameter_bracket d.lower_root.le d.root_upper.le).2
    have he : 0 ≤ analysisValue Rows.upP x - 1 := by linarith only [hp3]
    have hactual := Real.rpow_le_rpow hpos.1.le hparamUpper he
    have hupper := (upper_row_endpoint_power_enclosures hx).t_high_upper
    have hh : 0 < analysisValue MainRows.upTHi x :=
      (Real.rpow_pos_of_pos hpos.1 _).trans_le (hactual.trans hupper)
    linarith only [hh]
  have hprice (n w : ℝ) (hn : 0 < n) (hw : w < 1)
      (hd : analysisValue MainRows.upMD x * n * analysisValue MainRows.upJ x *
        analysisValue Rows.upTL x * analysisValue Rows.upP x <
          analysisValue MainRows.upG x * analysisValue MainRows.upTLo x * (analysisValue Rows.upP x - 1 - w))
      (ho : analysisValue MainRows.upMO x * n * analysisValue MainRows.upJ x *
        analysisValue Rows.upP x < analysisValue MainRows.upG x * (analysisValue Rows.upP x - 1 - w)) :
      InputZeroPrices (analysisValue Rows.upP x) (2 - d.multiplier)
        (scalarReferenceU (analysisValue Rows.upP x) d.root) (scalarTrialParameter d.root)
        w n (analysisValue MainRows.upMD x) (analysisValue MainRows.upMO x) := by
    let k := (analysisValue Rows.upP x - 1 - w) / analysisValue Rows.upP x
    have hk : 0 ≤ k := div_nonneg (by linarith only [hp3, hw]) hp0.le
    have hd' : analysisValue MainRows.upMD x * n * analysisValue MainRows.upJ x *
        analysisValue Rows.upTL x < analysisValue MainRows.upG x * analysisValue MainRows.upTLo x * k := by
      dsimp only [k]
      rw [show analysisValue MainRows.upG x * analysisValue MainRows.upTLo x *
        ((analysisValue Rows.upP x - 1 - w) / analysisValue Rows.upP x) =
        (analysisValue MainRows.upG x * analysisValue MainRows.upTLo x *
          (analysisValue Rows.upP x - 1 - w)) / analysisValue Rows.upP x by ring]
      exact (lt_div_iff₀ hp0).mpr hd
    have hd'' : analysisValue MainRows.upMD x * n * analysisValue MainRows.upJ x <
        analysisValue MainRows.upG x * k * (analysisValue MainRows.upTLo x / analysisValue Rows.upTL x) := by
      rw [show analysisValue MainRows.upG x * k *
        (analysisValue MainRows.upTLo x / analysisValue Rows.upTL x) =
        (analysisValue MainRows.upG x * k * analysisValue MainRows.upTLo x) / analysisValue Rows.upTL x by ring]
      apply (lt_div_iff₀ htl).mpr
      nlinarith only [hd']
    have ho' : analysisValue MainRows.upMO x * n * analysisValue MainRows.upJ x <
        analysisValue MainRows.upG x * k := by
      dsimp only [k]
      rw [← mul_div_assoc]
      exact (lt_div_iff₀ hp0).mpr ho
    refine ⟨input_coordinate_price hu ht hA (div_nonneg hTlo htl.le) hJ hk hn
      hcoef href.parameter_beta hd'', ?_⟩
    have h := input_coordinate_price (p := analysisValue Rows.upP x) (t := (1 : ℝ))
      hu (by norm_num) hA (by norm_num : (0 : ℝ) ≤ 1) hJ hk hn hcoef
      (by simp) (by simpa only [mul_one] using ho')
    simpa only [one_mul] using h
  have hfml := upper_row_zero_price_formulas x
  have hdL := Certificates.Main.UpLongcd.positive hx
  have hoL := Certificates.Main.UpLongco.positive hx
  have hdN := Certificates.Main.UpShortcd.positive hx
  have hoN := Certificates.Main.UpShortco.positive hx
  rw [hfml.1] at hdL
  rw [hfml.2.1] at hoL
  rw [hfml.2.2.1] at hdN
  rw [hfml.2.2.2] at hoN
  exact ⟨hprice 1 _ (by norm_num) hv1 (by nlinarith only [hdL]) (by nlinarith only [hoL]),
    hprice (19 / 50) _ (by norm_num) hvN (by nlinarith only [hdN]) (by nlinarith only [hoN])⟩

end HlawkaSchatten.AboveExponent.Uniform
