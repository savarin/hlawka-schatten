module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnPowerLossV2

/-! Actual signed off-column mass and original C(X), retaining both own unit identities. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def oldColumnMass (rho g X : ℝ) : ℝ :=
  max (rho ^ (17 / 4 : ℝ) * (1 - X) + g ^ (17 / 4 : ℝ)) (2 * g ^ (17 / 4 : ℝ))

theorem column_signed_off_mass {p rho g X w0 w1 v0 v1 : ℝ}
    (hp : 0 < p) (hrho : 0 ≤ rho) (hg : 0 ≤ g) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (hmass : X + w0 ^ p + w1 ^ p = 1)
    (hv0 : -g ≤ v0) (hv1 : -g ≤ v1) (hup0 : v0 ≤ rho * w0) (hup1 : v1 ≤ rho * w1) :
    |v0| ^ p + |v1| ^ p ≤ max (rho ^ p * (1 - X) + g ^ p) (2 * g ^ p) := by
  have hRp := Real.rpow_nonneg hrho p
  have hgp := Real.rpow_nonneg hg p
  have hm0 := mul_nonneg hRp (Real.rpow_nonneg hw0 p)
  have hm1 := mul_nonneg hRp (Real.rpow_nonneg hw1 p)
  have hmassR : rho ^ p * (w0 ^ p + w1 ^ p) = rho ^ p * (1 - X) := by
    congr 1
    linarith only [hmass]
  have hpos0 (hv : 0 ≤ v0) : |v0| ^ p ≤ rho ^ p * w0 ^ p := by
    rw [abs_of_nonneg hv]
    have h := Real.rpow_le_rpow hv hup0 hp.le
    rwa [Real.mul_rpow hrho hw0] at h
  have hpos1 (hv : 0 ≤ v1) : |v1| ^ p ≤ rho ^ p * w1 ^ p := by
    rw [abs_of_nonneg hv]
    have h := Real.rpow_le_rpow hv hup1 hp.le
    rwa [Real.mul_rpow hrho hw1] at h
  by_cases hv0pos : 0 ≤ v0
  · by_cases hv1pos : 0 ≤ v1
    · apply le_trans _ (le_max_left _ _)
      have h0 := hpos0 hv0pos
      have h1 := hpos1 hv1pos
      nlinarith only [h0, h1, hmassR, hgp]
    · have hneg : |v1| ≤ g := by rw [abs_of_neg (lt_of_not_ge hv1pos)]; linarith only [hv1]
      have h1 := Real.rpow_le_rpow (abs_nonneg v1) hneg hp.le
      have h0 := hpos0 hv0pos
      apply le_trans _ (le_max_left _ _)
      nlinarith only [h0, h1, hm1, hmassR]
  · have hneg : |v0| ≤ g := by rw [abs_of_neg (lt_of_not_ge hv0pos)]; linarith only [hv0]
    have h0 := Real.rpow_le_rpow (abs_nonneg v0) hneg hp.le
    by_cases hv1pos : 0 ≤ v1
    · have h1 := hpos1 hv1pos
      apply le_trans _ (le_max_left _ _)
      nlinarith only [h0, h1, hm0, hmassR]
    · have hneg1 : |v1| ≤ g := by rw [abs_of_neg (lt_of_not_ge hv1pos)]; linarith only [hv1]
      have h1 := Real.rpow_le_rpow (abs_nonneg v1) hneg1 hp.le
      apply le_trans _ (le_max_right _ _)
      linarith only [h0, h1]

theorem column_mass_exponent_transport {p rho g X : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hrho : 0 < rho) (hg : 0 ≤ g) (hgr : g ≤ rho) (hX : X ∈ Icc (0 : ℝ) 1) :
    max (rho ^ p * (1 - X) + g ^ p) (2 * g ^ p) ≤
      rho ^ (p - 17 / 4) * oldColumnMass rho g X := by
  have hDelta : 0 ≤ p - (17 / 4 : ℝ) := by linarith only [hp]
  have heR : rho ^ p = rho ^ (17 / 4 : ℝ) * rho ^ (p - 17 / 4) := by
    conv_lhs => rw [show p = (17 / 4 : ℝ) + (p - 17 / 4) by ring,
      Real.rpow_add_of_nonneg hrho.le (by norm_num) hDelta]
  have heG : g ^ p = g ^ (17 / 4 : ℝ) * g ^ (p - 17 / 4) := by
    conv_lhs => rw [show p = (17 / 4 : ℝ) + (p - 17 / 4) by ring,
      Real.rpow_add_of_nonneg hg (by norm_num) hDelta]
  have hG : g ^ p ≤ g ^ (17 / 4 : ℝ) * rho ^ (p - 17 / 4) := by
    rw [heG]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg hgr hDelta) (Real.rpow_nonneg hg _)
  have hR := Real.rpow_nonneg hrho.le (p - 17 / 4)
  have h0 := mul_le_mul_of_nonneg_left
    (le_max_left (rho ^ (17 / 4 : ℝ) * (1 - X) + g ^ (17 / 4 : ℝ))
      (2 * g ^ (17 / 4 : ℝ))) hR
  have h1 := mul_le_mul_of_nonneg_left
    (le_max_right (rho ^ (17 / 4 : ℝ) * (1 - X) + g ^ (17 / 4 : ℝ))
      (2 * g ^ (17 / 4 : ℝ))) hR
  unfold oldColumnMass
  apply max_le
  · rw [heR]
    nlinarith only [h0, hG]
  · nlinarith only [h1, hG]

theorem oldColumnMass_bounds {rho g X : ℝ}
    (hrho : rho ∈ Icc (0 : ℝ) (153 / 200 : ℝ)) (hg : g ∈ Icc (0 : ℝ) (27 / 50 : ℝ))
    (hX : X ∈ Icc (0 : ℝ) 1) : 0 ≤ oldColumnMass rho g X ∧ oldColumnMass rho g X < (2 / 5 : ℝ) := by
  have hR := Real.rpow_le_rpow hrho.1 hrho.2 (by norm_num : (0 : ℝ) ≤ 17 / 4)
  have hG := Real.rpow_le_rpow hg.1 hg.2 (by norm_num : (0 : ℝ) ≤ 17 / 4)
  have hR0 := Real.rpow_nonneg hrho.1 (17 / 4 : ℝ)
  have hRp := mul_le_mul_of_nonneg_left (show 1 - X ≤ 1 by linarith only [hX.1]) hR0
  unfold oldColumnMass
  constructor
  · exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hg.1 _)).trans (le_max_right _ _)
  · apply max_lt_iff.mpr
    constructor
    · nlinarith only [hRp, hR, hG, original_column_loss_mass_cap.1]
    · linarith only [hG, original_column_loss_mass_cap.2]

theorem column_actual_signed_head_lower {p rho g X b w0 w1 v0 v1 : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hrho : 0 < rho) (hrho1 : rho ≤ (153 / 200 : ℝ))
    (hg : 0 ≤ g) (hg54 : g ≤ (27 / 50 : ℝ)) (hgr : g ≤ rho) (hX : X ∈ Icc (0 : ℝ) 1)
    (hb : 0 ≤ b) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (hactualTotal : X + w0 ^ p + w1 ^ p = 1)
    (hactualPair : b ^ p + |v0| ^ p + |v1| ^ p = 1)
    (hv0 : -g ≤ v0) (hv1 : -g ≤ v1) (hup0 : v0 ≤ rho * w0) (hup1 : v1 ≤ rho * w1) :
    1 - (91 / 100 : ℝ) * oldColumnMass rho g X ≤ b ^ (p - 1) := by
  have hmass := column_signed_off_mass (by linarith only [hp] : 0 < p) hrho.le hg hw0 hw1
    hactualTotal hv0 hv1 hup0 hup1
  have htransport := column_mass_exponent_transport hp hrho hg hgr hX
  have hY := oldColumnMass_bounds ⟨hrho.le, hrho1⟩ ⟨hg, hg54⟩ hX
  apply column_actual_head_power_lower hp hrho hrho1 ⟨hY.1, hY.2.le⟩ hb
    (show b ^ p + (|v0| ^ p + |v1| ^ p) = 1 by linarith only [hactualPair])
  have h := hmass.trans htransport
  nlinarith only [h]

end HlawkaSchatten.AboveExponent.UpperRay
