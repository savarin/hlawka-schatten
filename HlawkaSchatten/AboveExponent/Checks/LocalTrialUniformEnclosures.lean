module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosuresV2
public import Mathlib.Tactic.Positivity
/-! Uniform norms and gradient coordinates from coupled endpoint enclosures. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

noncomputable def trialGamma (p : ℝ) : ℝ := (3 : ℝ) ^ (1 / p) / 3
noncomputable def trialM (t p : ℝ) : ℝ := trialNorm 2 1 t p
noncomputable def trialN (t p : ℝ) : ℝ := trialNorm 1 2 ((1-t)/2) p
noncomputable def trialX (t p : ℝ) : ℝ := (t / trialM t p) ^ (p-1)
noncomputable def trialY (t p : ℝ) : ℝ := (((1-t)/2) / trialN t p) ^ (p-1)

theorem gamma_endpoint_bounds {e p E L U : ℝ} (he : 0 < e) (hep : e ≤ p)
    (hpE : p ≤ E) (hL : L ≤ (3 : ℝ) ^ (1/E)) (hU : (3 : ℝ) ^ (1/e) ≤ U) :
    L / 3 ≤ trialGamma p ∧ trialGamma p ≤ U / 3 := by
  have hp : 0 < p := he.trans_le hep
  have hEP : 1/E ≤ 1/p := one_div_le_one_div_of_le hp hpE
  have hpe : 1/p ≤ 1/e := one_div_le_one_div_of_le he hep
  constructor
  · exact div_le_div_of_nonneg_right
      (hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hEP)) (by norm_num)
  · exact div_le_div_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hpe).trans hU) (by norm_num)

theorem point_endpoint_bounds {e p E t ML MU NL NU XL XU YL YU : ℝ}
    (he : 1 ≤ e) (hep : e ≤ p) (hpE : p ≤ E) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hML0 : 0 < ML) (hNL0 : 0 < NL)
    (hML : ML ≤ trialM t E) (hMU : trialM t e ≤ MU)
    (hNL : NL ≤ trialN t E) (hNU : trialN t e ≤ NU)
    (hXL : XL ≤ (t/MU)^(E-1)) (hXU : (t/ML)^(e-1) ≤ XU)
    (hYL : YL ≤ (((1-t)/2)/NU)^(E-1)) (hYU : (((1-t)/2)/NL)^(e-1) ≤ YU) :
    (ML ≤ trialM t p ∧ trialM t p ≤ MU) ∧
    (NL ≤ trialN t p ∧ trialN t p ≤ NU) ∧
    (XL ≤ trialX t p ∧ trialX t p ≤ XU) ∧
    (YL ≤ trialY t p ∧ trialY t p ≤ YU) := by
  have he0 : 0 < e := lt_of_lt_of_le (by norm_num) he
  have hp0 : 0 < p := he0.trans_le hep
  have hz0 : 0 ≤ (1-t)/2 := by positivity
  have hz1 : (1-t)/2 ≤ 1 := by linarith
  have hM := trialNorm_exponent_bounds (m:=2) (n:=1) (by norm_num) (by norm_num)
    ht0 ht1 he0 hep hpE
  have hN := trialNorm_exponent_bounds (m:=1) (n:=2) (by norm_num) (by norm_num)
    hz0 hz1 he0 hep hpE
  have hMB : ML ≤ trialM t p ∧ trialM t p ≤ MU :=
    ⟨hML.trans hM.1, hM.2.trans hMU⟩
  have hNB : NL ≤ trialN t p ∧ trialN t p ≤ NU :=
    ⟨hNL.trans hN.1, hN.2.trans hNU⟩
  have hM1 : 1 ≤ trialM t p :=
    trialNorm_one_le (by norm_num) (by norm_num) ht0 hp0
  have hN1 : 1 ≤ trialN t p :=
    trialNorm_one_le (by norm_num) (by norm_num) hz0 hp0
  have hX := coordinate_power_bounds ht0 ht1 hM1 hML0 hMB.1 hMB.2 he hep hpE
  have hY := coordinate_power_bounds hz0 hz1 hN1 hNL0 hNB.1 hNB.2 he hep hpE
  exact ⟨hMB,hNB,⟨hXL.trans hX.1,hX.2.trans hXU⟩,⟨hYL.trans hY.1,hY.2.trans hYU⟩⟩

theorem lower_line_transport {A B l ML XL NU gL M X N g : ℝ}
    (hAB : A ≤ B) (hB : B ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hM : ML ≤ M) (hX : XL ≤ X) (hN : N ≤ NU) (hg : gL ≤ g)
    (hstrict : 0 < (2-l)*(ML+XL*(B-A))+l*gL*(2-B)-2*NU) :
    0 < (2-l)*(M+X*(B-A))+l*g*(2-B)-2*N := by
  have h1 := mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr hAB)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hM h1) (by linarith : 0 ≤ 2-l)
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hl0)
    (by linarith : 0 ≤ 2-B)
  linarith

theorem left_slope_transport {l XU YU gL X Y g : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hX : X ≤ XU) (hY : Y ≤ YU) (hg : gL ≤ g)
    (hstrict : 0 < l*gL-(2-l)*XU-2*YU) : 0 < l*g-(2-l)*X-2*Y := by
  have h1 := mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ 2-l)
  have h2 := mul_le_mul_of_nonneg_left hg hl0
  linarith

theorem upper_value_transport {A u NL MU gU N M g : ℝ}
    (hA : A ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hN : NL ≤ N) (hM : M ≤ MU) (hg : g ≤ gU)
    (hweak : 0 ≤ 2*NL-(2-u)*MU-u*gU*(2-A)) :
    0 ≤ 2*N-(2-u)*M-u*g*(2-A) := by
  have h1 := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ 2-u)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hu0)
    (by linarith : 0 ≤ 2-A)
  linarith

theorem right_slope_transport {u XL YL gU X Y g : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hX : XL ≤ X) (hY : YL ≤ Y) (hg : g ≤ gU)
    (hstrict : 0 < (2-u)*XL+2*YL-u*gU) : 0 < (2-u)*X+2*Y-u*g := by
  have h1 := mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ 2-u)
  have h2 := mul_le_mul_of_nonneg_left hg hu0
  linarith
end HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
