module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairHeadProfileV3

/-! Actual jointly formed pair-head floor, retaining both signed off-diagonal coordinates. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem signed_two_off_mass {p R g w0 w1 v0 v1 : ℝ}
    (hp : 0 < p) (hg : 0 ≤ g) (hgR : g ≤ R) (hR : 0 ≤ R)
    (hw0 : w0 ∈ Icc (0 : ℝ) 1) (hw1 : w1 ∈ Icc (0 : ℝ) 1)
    (hmass : w0 ^ p + w1 ^ p ≤ 1)
    (hv0 : -g ≤ v0) (hv1 : -g ≤ v1)
    (hup0 : v0 ≤ R * w0) (hup1 : v1 ≤ R * w1) :
    |v0| ^ p + |v1| ^ p ≤ R ^ p + g ^ p := by
  have hRp := Real.rpow_nonneg hR p
  have hgp := Real.rpow_nonneg hg p
  have habs0 : |v0| ≤ max g R := by
    apply abs_le.mpr
    constructor
    · linarith only [hv0, le_max_left g R]
    · have hw := mul_le_mul_of_nonneg_left hw0.2 hR
      linarith only [hup0, hw, le_max_right g R]
  have habs1 : |v1| ≤ max g R := by
    apply abs_le.mpr
    constructor
    · linarith only [hv1, le_max_left g R]
    · have hw := mul_le_mul_of_nonneg_left hw1.2 hR
      linarith only [hup1, hw, le_max_right g R]
  rw [max_eq_right hgR] at habs0 habs1
  have hR0 := Real.rpow_le_rpow (abs_nonneg v0) habs0 hp.le
  have hR1 := Real.rpow_le_rpow (abs_nonneg v1) habs1 hp.le
  by_cases hv0pos : 0 ≤ v0
  · by_cases hv1pos : 0 ≤ v1
    · have h0 := Real.rpow_le_rpow hv0pos hup0 hp.le
      have h1 := Real.rpow_le_rpow hv1pos hup1 hp.le
      rw [Real.mul_rpow hR hw0.1] at h0
      rw [Real.mul_rpow hR hw1.1] at h1
      rw [abs_of_nonneg hv0pos, abs_of_nonneg hv1pos]
      have hm := mul_le_mul_of_nonneg_left hmass hRp
      nlinarith only [h0, h1, hm, hgp]
    · have habs : |v1| ≤ g := by rw [abs_of_neg (lt_of_not_ge hv1pos)]; linarith only [hv1]
      have h1 := Real.rpow_le_rpow (abs_nonneg v1) habs hp.le
      exact add_le_add hR0 h1
  · have habs : |v0| ≤ g := by rw [abs_of_neg (lt_of_not_ge hv0pos)]; linarith only [hv0]
    have h0 := Real.rpow_le_rpow (abs_nonneg v0) habs hp.le
    have hsum := add_le_add h0 hR1
    linarith only [hsum]

theorem short_pair_actual_head_floor {p R b w0 w1 v0 v1 : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hR : R ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ))
    (hb : b ∈ Icc (0 : ℝ) 1) (hw0 : w0 ∈ Icc (0 : ℝ) 1)
    (hw1 : w1 ∈ Icc (0 : ℝ) 1) (hmass : w0 ^ p + w1 ^ p ≤ 1)
    (hv0 : -(11 / 25 : ℝ) ≤ v0) (hv1 : -(11 / 25 : ℝ) ≤ v1)
    (hup0 : v0 ≤ R * w0) (hup1 : v1 ≤ R * w1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1) : shortPairHeadFloor R ≤ b := by
  have hp0 : 0 < p := by linarith only [hp]
  have hR0 : 0 ≤ R := by linarith only [hR.1]
  have hR1 : R ≤ 1 := by linarith only [hR.2]
  have hmassoff := signed_two_off_mass hp0 (by norm_num : (0 : ℝ) ≤ 11 / 25) hR.1 hR0
    hw0 hw1 hmass hv0 hv1 hup0 hup1
  have hRp := Real.rpow_le_rpow_of_exponent_ge' hR0 hR1 (by norm_num : (0 : ℝ) ≤ 17 / 4) hp
  have hgp := Real.rpow_le_rpow_of_exponent_ge' (by norm_num : (0 : ℝ) ≤ 11 / 25)
    (by norm_num : (11 / 25 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 17 / 4) hp
  have hbp := Real.rpow_le_rpow_of_exponent_ge' hb.1 hb.2 (by norm_num : (0 : ℝ) ≤ 17 / 4) hp
  have hq : shortPairHeadBase R ≤ b ^ (17 / 4 : ℝ) := by
    unfold shortPairHeadBase
    linarith only [hmassoff, hactual, hRp, hgp, hbp]
  have hr := Real.rpow_le_rpow (shortPairHeadBase_pos hR).le hq
    (by norm_num : (0 : ℝ) ≤ 4 / 17)
  rw [← Real.rpow_mul hb.1] at hr
  norm_num only [show (17 / 4 : ℝ) * (4 / 17 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  exact hr

end HlawkaSchatten.AboveExponent.UpperRay
