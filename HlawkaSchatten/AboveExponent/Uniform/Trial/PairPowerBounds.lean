/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarNorms
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.FixedScalars

/-! Actual pair-power bounds used by both coefficient and pair-endpoint payments. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

theorem inverse_power_increment {x gamma : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ gamma) :
    1 - gamma * x ≤ (1 + x) ^ (-gamma) ∧ (1 + x) ^ (-gamma) ≤ 1 := by
  have hx1 : 0 < 1 + x := by linarith only [hx]
  have hlog := Real.log_le_sub_one_of_pos hx1
  have hm := mul_le_mul_of_nonneg_left hlog hg
  have he := Real.add_one_le_exp (Real.log (1 + x) * (-gamma))
  constructor
  · rw [Real.rpow_def_of_pos hx1]
    nlinarith only [hm, he]
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hx]) (neg_nonpos.mpr hg)

theorem scalarCPower_actual_base {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    scalarCPower p r = (1 + 2 * r * scalarTrialR p r) ^ (-scalarTrialGamma p) := by
  dsimp only [scalarCPower, scalarPairBase, scalarTrialR]
  rw [scalar_nonnegative_power_pred hp hr]
  congr 1
  ring

theorem scalarCPower_bracket_bound {p r b Rh : ℝ}
    (hpL : 27 / 10 ≤ p) (hpU : p ≤ 17 / 4)
    (hr : 0 ≤ r) (hrb : r ≤ b) (hRh : scalarTrialR p r ≤ Rh) :
    1 - 2 * b * Rh ≤ scalarCPower p r ∧
      1 - scalarCPower p r ≤ 2 * scalarTrialGamma p * r * scalarTrialR p r ∧
      scalarCPower p r ≤ 1 := by
  have hp1 : 1 < p := by linarith only [hpL]
  have hR0 : 0 ≤ scalarTrialR p r := Real.rpow_nonneg hr _
  have hb0 : 0 ≤ b := hr.trans hrb
  have hgamma := uniform_gamma_bounds hpL hpU
  have hg0 : 0 ≤ scalarTrialGamma p := le_trans (by norm_num) hgamma.1
  have hg1 : scalarTrialGamma p ≤ 1 := by
    dsimp only [scalarTrialGamma]
    linarith only [hgamma.2]
  have hx0 : 0 ≤ 2 * r * scalarTrialR p r := by positivity
  have h := inverse_power_increment hx0 hg0
  rw [← scalarCPower_actual_base hp1 hr] at h
  have hprod := mul_le_mul hrb hRh hR0 hb0
  have hscale := mul_le_mul_of_nonneg_right hg1 hx0
  have hcost : scalarTrialGamma p * (2 * r * scalarTrialR p r) ≤ 2 * b * Rh := by
    nlinarith only [hprod, hscale]
  exact ⟨by nlinarith only [h.1, hcost], by nlinarith only [h.1], h.2⟩

theorem scalarCPower_le_referenceC {p r : ℝ} (hp : 2 ≤ p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarCPower p r ≤ scalarReferenceC p r ∧ scalarReferenceC p r ≤ 1 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hpair0 := (scalarTrial_positive (p := p) hr0 hr15).2.2.1
  have hpair1 : 1 ≤ scalarPairBase p r := by
    dsimp only [scalarPairBase]
    nlinarith only [Real.rpow_nonneg hr0 p]
  have hC0 : 0 < scalarReferenceC p r := Real.rpow_pos_of_pos hpair0 _
  have hC1 : scalarReferenceC p r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hpair1
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hp0.le)
  have hpower := Real.rpow_le_rpow_of_exponent_ge hC0 hC1
    (show (1 : ℝ) ≤ p - 1 by linarith only [hp])
  rw [Real.rpow_one, (scalarReference_power_bindings hp0 hr0 hr15).2.2] at hpower
  exact ⟨hpower, hC1⟩

end HlawkaSchatten.AboveExponent.Uniform
