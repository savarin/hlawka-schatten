module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicUpperMonotone
public import HlawkaSchatten.AboveExponent.UpperRay.FixedTrialTransfer

/-! Every actual cyclic maximizer lies strictly below one on the closed upper ray. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Set

theorem cyclic_maximizer_lt_one {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : t ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p t = cyclicConstant p) :
    t < 1 := by
  have hp2 : 2 < p := by linarith
  have hbound := (FixedTrial.inverse_cyclic_bounds hp).2.le
  have hzero := cyclicCostPerInput_eq_zero_of_maximizer hp2 ht hmax
  have hnonneg {u : ℝ} (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
      0 ≤ cyclicCostPerInput p (1 / cyclicConstant p) u :=
    cyclicCostPerInput_nonneg hp2 hu
  by_contra h
  have ht1 : 1 ≤ t := le_of_not_gt h
  rcases lt_or_eq_of_le ht1 with hgt | heq
  · have hm := cyclicCost_strictMono_upper hp hbound
      (by norm_num : (1 : ℝ) ∈ Icc (1 : ℝ) 2) ⟨ht1, ht.2⟩ hgt
    have hn := hnonneg (by norm_num : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2)
    linarith only [hzero, hm, hn]
  · have htone : t = 1 := heq.symm
    subst t
    have hmin : IsMinOn (cyclicCostPerInput p (1 / cyclicConstant p))
        (Icc (1 / 2 : ℝ) 2) 1 := by
      intro u hu
      rw [hzero]
      exact hnonneg hu
    have hlocal : IsLocalMin (cyclicCostPerInput p (1 / cyclicConstant p)) 1 :=
      hmin.isLocalMin (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2))
    have hz := hlocal.hasDerivAt_eq_zero
      (hasDerivAt_cyclicCostPerInput hp2 (1 / cyclicConstant p) (by norm_num : (0 : ℝ) < 1))
    have hg := cyclicCostSlope_pos_upper hp hbound (by norm_num : (1 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 2)
    linarith only [hz, hg]

end HlawkaSchatten.AboveExponent.UpperRay
