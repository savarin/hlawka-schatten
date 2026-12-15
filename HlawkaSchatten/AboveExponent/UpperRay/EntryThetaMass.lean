module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryPowerSegments

/-! Original theta argument: exact mass minimization, without a sampled mass or sign shortcut. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem entry_theta_mass_min {x z k P d : ℝ} (hx : 0 < x) (hz : 0 ≤ z)
    (hk : (21 / 100 : ℝ) ≤ k) (hP0 : (24 / 25 : ℝ) * x ≤ P)
    (hP1 : x + (119 / 500 : ℝ) - k ≤ P)
    (hbalance : z * P + (29 / 50 : ℝ) * k ≤ x * d) :
    min ((x * z + (7 / 250 : ℝ) * z + 609 / 5000) / x)
      (((24 / 25 : ℝ) * x * z + (29 / 1250 : ℝ) * x + 3451 / 25000) / x) ≤ d := by
  have hpair0 := mul_le_mul_of_nonneg_left hP0 hz
  have hpair1 := mul_le_mul_of_nonneg_left hP1 hz
  by_cases hhigh : (119 / 500 : ℝ) + (1 / 25 : ℝ) * x ≤ k
  · apply (min_le_right _ _).trans
    apply (div_le_iff₀ hx).mpr
    nlinarith only [hpair0, hbalance, hhigh]
  · have hlow : k ≤ (119 / 500 : ℝ) + (1 / 25 : ℝ) * x := le_of_not_ge hhigh
    by_cases hzsmall : z ≤ (29 / 50 : ℝ)
    · apply (min_le_left _ _).trans
      apply (div_le_iff₀ hx).mpr
      have hm := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hzsmall)
      nlinarith only [hpair1, hbalance, hm]
    · apply (min_le_right _ _).trans
      apply (div_le_iff₀ hx).mpr
      have hm := mul_le_mul_of_nonneg_left hlow
        (show 0 ≤ z - (29 / 50 : ℝ) by linarith only [hzsmall])
      nlinarith only [hpair1, hbalance, hm]

theorem entry_theta_mass_small_x {x z : ℝ} (hx : 0 < x) (hxhi : x ≤ (3 / 4 : ℝ))
    (hz : z ∈ Icc (0 : ℝ) (69 / 100 : ℝ)) :
    (31 / 25 : ℝ) * z <
      min ((x * z + (7 / 250 : ℝ) * z + 609 / 5000) / x)
        (((24 / 25 : ℝ) * x * z + (29 / 1250 : ℝ) * x + 3451 / 25000) / x) := by
  apply lt_min
  · apply (lt_div_iff₀ hx).mpr
    have hm := mul_le_mul_of_nonneg_right hxhi hz.1
    nlinarith only [hm, hz.2]
  · apply (lt_div_iff₀ hx).mpr
    have hm := mul_le_mul_of_nonneg_left hz.2 hx.le
    nlinarith only [hm, hxhi]

theorem entry_theta_mass_small_z {x z : ℝ} (hx : 0 < x) (hxhi : x ≤ (1 : ℝ))
    (hz : z ∈ Icc (0 : ℝ) (57 / 100 : ℝ)) :
    (31 / 25 : ℝ) * z <
      min ((x * z + (7 / 250 : ℝ) * z + 609 / 5000) / x)
        (((24 / 25 : ℝ) * x * z + (29 / 1250 : ℝ) * x + 3451 / 25000) / x) := by
  apply lt_min
  · apply (lt_div_iff₀ hx).mpr
    have hm := mul_le_mul_of_nonneg_right hxhi hz.1
    nlinarith only [hm, hz.2]
  · apply (lt_div_iff₀ hx).mpr
    have hm := mul_le_mul_of_nonneg_left hz.2 hx.le
    nlinarith only [hm, hxhi]

theorem entry_theta_mass_terminal {x z k P d : ℝ} (hx : 0 < x) (hxhi : x ≤ (1 : ℝ))
    (hz : 0 ≤ z) (hk : (21 / 100 : ℝ) ≤ k) (hP0 : (24 / 25 : ℝ) * x ≤ P)
    (hP1 : x + (119 / 500 : ℝ) - k ≤ P)
    (hbalance : z * P + (29 / 50 : ℝ) * k ≤ x * d) :
    min ((257 / 250 : ℝ) * z + 609 / 5000)
      ((24 / 25 : ℝ) * z + 4031 / 25000) ≤ d := by
  have hD := entry_theta_mass_min hx hz hk hP0 hP1 hbalance
  apply le_trans _ hD
  apply min_le_min
  · apply (le_div_iff₀ hx).mpr
    have hm := mul_le_mul_of_nonneg_right hxhi
      (show 0 ≤ (7 / 250 : ℝ) * z + 609 / 5000 by positivity)
    nlinarith only [hm]
  · apply (le_div_iff₀ hx).mpr
    have hm := mul_le_mul_of_nonneg_right hxhi (by norm_num : (0 : ℝ) ≤ 3451 / 25000)
    nlinarith only [hm]

end HlawkaSchatten.AboveExponent.UpperRay
