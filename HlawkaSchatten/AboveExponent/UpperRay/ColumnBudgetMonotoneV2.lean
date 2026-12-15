module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnOffMass

/-! Original closed-X budget monotonicity: max join and coordinate zeros are retained. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def columnScore (rho g ell X : ℝ) : ℝ :=
  1 - (91 / 100 : ℝ) * oldColumnMass rho g X - ell * X ^ (13 / 17 : ℝ)

theorem rpow_column_sub_lower {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    (13 / 17 : ℝ) * (y - x) ≤ y ^ (13 / 17 : ℝ) - x ^ (13 / 17 : ℝ) := by
  have hcont : ContinuousOn (fun z : ℝ => z ^ (13 / 17 : ℝ)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 13 / 17)).continuousOn
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun z : ℝ => z ^ (13 / 17 : ℝ))
        ((13 / 17 : ℝ) * z ^ ((13 / 17 : ℝ) - 1)) z := by
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id z).rpow_const (p := (13 / 17 : ℝ)) (Or.inl hz.ne')
  have hdiff : DifferentiableOn ℝ (fun z : ℝ => z ^ (13 / 17 : ℝ)) (interior (Icc (0 : ℝ) 1)) := by
    intro z hz
    have hz' : z ∈ Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using hz
    exact (hd z hz'.1).differentiableAt.differentiableWithinAt
  have hderiv : ∀ z ∈ interior (Icc (0 : ℝ) 1),
      (13 / 17 : ℝ) ≤ deriv (fun z : ℝ => z ^ (13 / 17 : ℝ)) z := by
    intro z hz
    have hz' : z ∈ Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using hz
    rw [(hd z hz'.1).deriv]
    have h := Real.rpow_le_rpow_of_nonpos hz'.1 hz'.2.le
      (by norm_num : (13 / 17 : ℝ) - 1 ≤ 0)
    rw [Real.one_rpow] at h
    nlinarith only [h]
  exact (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hcont hdiff hderiv x hx y hy hxy

theorem oldColumnMass_antitone_X {rho g : ℝ} (hrho : 0 ≤ rho) : Antitone (oldColumnMass rho g) := by
  intro x y hxy
  unfold oldColumnMass
  apply max_le_max
  · have h := mul_le_mul_of_nonneg_left
      (show 1 - y ≤ 1 - x by linarith only [hxy]) (Real.rpow_nonneg hrho (17 / 4 : ℝ))
    linarith only [h]
  · exact le_rfl

theorem oldColumnMass_lipschitz_X {rho g x y : ℝ} (hrho : 0 ≤ rho) (hxy : x ≤ y) :
    oldColumnMass rho g x - oldColumnMass rho g y ≤ rho ^ (17 / 4 : ℝ) * (y - x) := by
  have hR := Real.rpow_nonneg hrho (17 / 4 : ℝ)
  have hDelta := mul_nonneg hR (sub_nonneg.mpr hxy)
  have h0 := le_max_left (rho ^ (17 / 4 : ℝ) * (1 - y) + g ^ (17 / 4 : ℝ))
    (2 * g ^ (17 / 4 : ℝ))
  have h1 := le_max_right (rho ^ (17 / 4 : ℝ) * (1 - y) + g ^ (17 / 4 : ℝ))
    (2 * g ^ (17 / 4 : ℝ))
  have hbound : oldColumnMass rho g x ≤ oldColumnMass rho g y + rho ^ (17 / 4 : ℝ) * (y - x) := by
    unfold oldColumnMass
    apply max_le
    · nlinarith only [h0]
    · linarith only [h1, hDelta]
  linarith only [hbound]

theorem columnScore_zero_monotone {rho g : ℝ} (hrho : 0 ≤ rho) : Monotone (columnScore rho g 0) := by
  intro x y hxy
  have h := oldColumnMass_antitone_X (g := g) hrho hxy
  unfold columnScore
  nlinarith only [h]

theorem columnScore_max_antitone {rho g : ℝ} (hrho : rho ∈ Icc (0 : ℝ) (153 / 200 : ℝ)) :
    AntitoneOn (columnScore rho g (639 / 1000 : ℝ)) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hmass := oldColumnMass_lipschitz_X (g := g) hrho.1 hxy
  have hpow := rpow_column_sub_lower hx hy hxy
  have hR := Real.rpow_le_rpow hrho.1 hrho.2 (by norm_num : (0 : ℝ) ≤ 17 / 4)
  have hG := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 50) (17 / 4 : ℝ)
  have hRcap : rho ^ (17 / 4 : ℝ) ≤ (2 / 5 : ℝ) := by
    nlinarith only [hR, hG, original_column_loss_mass_cap.1]
  have hc : (91 / 100 : ℝ) * rho ^ (17 / 4 : ℝ) ≤ (639 / 1000 : ℝ) * (13 / 17 : ℝ) := by
    nlinarith only [hRcap]
  have hcm := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy)
  have hm := mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℝ) ≤ 91 / 100)
  have hp := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 639 / 1000)
  unfold columnScore
  nlinarith only [hcm, hm, hp]

theorem column_budget_endpoint_payments {rho g ell X l u C loss : ℝ}
    (hrho : rho ∈ Icc (0 : ℝ) (153 / 200 : ℝ))
    (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hl : l ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hX : X ∈ Icc l u)
    (h0 : 2 * C + loss < 1 - (91 / 100 : ℝ) * oldColumnMass rho g l)
    (h1 : (639 / 1000 : ℝ) * u ^ (13 / 17 : ℝ) + (1361 / 1000 : ℝ) * C + loss <
      1 - (91 / 100 : ℝ) * oldColumnMass rho g u) :
    ell * X ^ (13 / 17 : ℝ) + (2 - ell) * C + loss <
      1 - (91 / 100 : ℝ) * oldColumnMass rho g X := by
  have hx : X ∈ Icc (0 : ℝ) 1 := ⟨hl.1.trans hX.1, hX.2.trans hu.2⟩
  have hz := columnScore_zero_monotone (g := g) hrho.1 hX.1
  have hm := columnScore_max_antitone (g := g) hrho hx hu hX.2
  unfold columnScore at hz hm
  have h0' : loss + 2 * C < 1 - (91 / 100 : ℝ) * oldColumnMass rho g X := by
    nlinarith only [hz, h0]
  have h1' : (639 / 1000 : ℝ) * X ^ (13 / 17 : ℝ) + loss + (1361 / 1000 : ℝ) * C <
      1 - (91 / 100 : ℝ) * oldColumnMass rho g X := by nlinarith only [hm, h1]
  have h := entry_theta_lambda_interpolate hell0 hell h0' h1'
  nlinarith only [h]

end HlawkaSchatten.AboveExponent.UpperRay
