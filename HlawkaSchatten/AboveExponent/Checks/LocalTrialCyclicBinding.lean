module
public import HlawkaSchatten.AboveExponent.Checks.LocalTrialPayments
public import HlawkaSchatten.AboveExponent.Cyclic.LocalTrialExistence
/-! Literal generated local-trial formulas are exactly the canonical cyclic cost and slope. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.AboveExponent LocalTrialEnclosures Set

theorem trialM_eq_cyclicA (t p : ℝ) : trialM t p = cyclicA p t := by
  simp only [trialM, trialNorm, one_mul, cyclicA, add_comm]

theorem two_trialN_eq_cyclicB {t p : ℝ} (ht : t ≤ 1) (hp : 0 < p) :
    2 * trialN t p = cyclicB p t := by
  have hz : 0 ≤ 1-t := sub_nonneg.mpr ht
  have hpow : (0:ℝ) < (2:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 ≤ 1+2*((1-t)/2)^p := by positivity
  have he : 2*(1-t)^p+(2:ℝ)^p = (2:ℝ)^p*(1+2*((1-t)/2)^p) := by
    rw [Real.div_rpow hz (by norm_num)]
    field_simp [hpow.ne']
    <;> ring
  have hr : ((2:ℝ)^p)^(1/p) = 2 := by
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp.ne', Real.rpow_one]
  unfold trialN trialNorm cyclicB
  rw [abs_of_nonneg hz, he, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hb, hr]

theorem trialX_eq_cyclic_gradient {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p) :
    trialX t p = t^(p-1)/cyclicA p t^(p-1) := by
  have hM : 0 ≤ trialM t p := by
    unfold trialM trialNorm
    positivity
  rw [trialX, Real.div_rpow ht hM, trialM_eq_cyclicA]

theorem two_trialY_eq_cyclic_gradient {t p : ℝ} (ht : t ≤ 1) (hp : 2 < p) :
    2*trialY t p = 2*powerGradient p (1-t)/cyclicB p t^(p-1) := by
  have hz : 0 ≤ 1-t := sub_nonneg.mpr ht
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hgrad : powerGradient p (1-t) = (1-t)^(p-1) := by
    unfold powerGradient
    rw [abs_of_nonneg hz]
    rcases eq_or_lt_of_le hz with hzero | hpos
    · rw [← hzero, mul_zero, Real.zero_rpow (by linarith : p-1 ≠ 0)]
    · rw [← Real.rpow_add_one hpos.ne']
      congr 1
      ring
  have hB : 0 ≤ cyclicB p t := by unfold cyclicB; positivity
  unfold trialY
  rw [div_div, two_trialN_eq_cyclicB ht hp0, Real.div_rpow hz hB, hgrad]
  ring

theorem leftActual_eq_neg_slope (P : Parameters) {p : ℝ} (hp : 2 < p)
    (hA0 : 0 ≤ (P.A:ℝ)) (hA1 : (P.A:ℝ) ≤ 1) :
    leftActual P p = -cyclicCostSlope p P.l P.A := by
  have hx := trialX_eq_cyclic_gradient hA0 (lt_trans (by norm_num) hp)
  have hy := two_trialY_eq_cyclic_gradient hA1 hp
  unfold leftActual cyclicCostSlope trialGamma
  rw [hx]
  rw [← hy]
  ring

theorem rightActual_eq_slope (P : Parameters) {p : ℝ} (hp : 2 < p)
    (hB0 : 0 ≤ (P.B:ℝ)) (hB1 : (P.B:ℝ) ≤ 1) :
    rightActual P p = cyclicCostSlope p P.u P.B := by
  have hx := trialX_eq_cyclic_gradient hB0 (lt_trans (by norm_num) hp)
  have hy := two_trialY_eq_cyclic_gradient hB1 hp
  unfold rightActual cyclicCostSlope trialGamma
  rw [hx]
  rw [← hy]
  ring

theorem upperActual_eq_neg_cost (P : Parameters) {p : ℝ} (hp : 0 < p)
    (hA1 : (P.A:ℝ) ≤ 1) : upperActual P p = -cyclicCostPerInput p P.u P.A := by
  have hn := two_trialN_eq_cyclicB hA1 hp
  unfold upperActual cyclicCostPerInput trialGamma
  rw [trialM_eq_cyclicA]
  rw [← hn]
  ring

theorem lowerActual_eq_line (P : Parameters) {p : ℝ} (hp : 0 < p)
    (hA0 : 0 ≤ (P.A:ℝ)) (hA1 : (P.A:ℝ) ≤ 1) :
    lowerActual P p = (2-(P.l:ℝ))*(cyclicA p P.A+
      ((P.A:ℝ)^(p-1)/cyclicA p P.A^(p-1))*((P.B:ℝ)-(P.A:ℝ)))+
        (P.l:ℝ)*(3:ℝ)^(1/p)*(2-(P.B:ℝ))/3-cyclicB p P.A := by
  have hn := two_trialN_eq_cyclicB hA1 hp
  unfold lowerActual trialGamma
  rw [trialM_eq_cyclicA, trialX_eq_cyclic_gradient hA0 hp]
  rw [← hn]
  ring

theorem exists_canonical_trial (P : Parameters) {p : ℝ} (hp : criticalExponent < p)
    (hP : ParameterBounds P) (hA : (7/10:ℝ) < (P.A:ℝ))
    (hline : 0 < lowerActual P p) (hleft : 0 < leftActual P p)
    (hupper : 0 ≤ upperActual P p ∨ ((P.B:ℝ)=1 ∧ (P.u:ℝ)=1))
    (hright : 0 < rightActual P p ∨ (P.B:ℝ)=1) :
    ∃ tau m : ℝ, tau ∈ Ioo (P.A:ℝ) (P.B:ℝ) ∧ m ∈ Ioc (P.l:ℝ) (P.u:ℝ) ∧ m < 1 ∧
      cyclicCostPerInput p m tau = 0 ∧ cyclicCostSlope p m tau = 0 := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp0 : 0 < p := lt_trans (by norm_num) hp2
  have hA1 : (P.A:ℝ) ≤ 1 := hP.AB.le.trans hP.B_upper
  have hB0 : 0 ≤ (P.B:ℝ) := hP.A_lower.trans hP.AB.le
  apply exists_local_cyclic_trial hp hA hP.AB hP.B_upper hP.l_lower hP.lu hP.u_upper
  · rwa [lowerActual_eq_line P hp0 hP.A_lower hA1] at hline
  · rw [leftActual_eq_neg_slope P hp2 hP.A_lower hA1] at hleft
    linarith only [hleft]
  · rcases hupper with hu | he
    · left
      rw [upperActual_eq_neg_cost P hp0 hA1] at hu
      linarith only [hu]
    · exact Or.inr he
  · rcases hright with hr | he
    · left
      rwa [rightActual_eq_slope P hp2 hB0 hP.B_upper] at hr
    · exact Or.inr he
end HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
