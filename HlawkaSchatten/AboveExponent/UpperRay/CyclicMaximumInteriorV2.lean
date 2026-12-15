module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicUniformSlopeV2
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicStrictnessV2

/-! The unique actual cyclic maximizer lies in the original open interval (.70,1). -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Set

theorem cyclicCostSlope_strictMono_lower {p ell : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hell : ell ≤ (639 / 1000 : ℝ)) :
    StrictMonoOn (cyclicCostSlope p ell) (Icc (1 / 2 : ℝ) 1) := by
  have hp2 : 2 < p := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc (1 / 2 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_cyclicCostSlope hp2 ell (by linarith [ht.1])).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ Icc (1 / 2 : ℝ) 1 := interior_subset ht
    rw [(hasDerivAt_cyclicCostSlope hp2 ell (by linarith [ht'.1])).deriv]
    exact cyclicCostCurvature_pos_lower hp hell ht'.1 ht'.2

theorem cyclicCost_strictAnti_to_seventy {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    StrictAntiOn (cyclicCostPerInput p (1 / cyclicConstant p)) (Icc (1 / 2 : ℝ) (7 / 10 : ℝ)) := by
  have hp2 : 2 < p := by linarith
  have hm := (cyclicCostSlope_strictMono_lower hp (FixedTrial.inverse_cyclic_bounds hp).2.le).monotoneOn
  apply strictAntiOn_of_deriv_neg (convex_Icc (1 / 2 : ℝ) (7 / 10 : ℝ))
  · intro t ht
    exact (hasDerivAt_cyclicCostPerInput hp2 (1 / cyclicConstant p)
      (by linarith [ht.1])).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ Icc (1 / 2 : ℝ) (7 / 10 : ℝ) := interior_subset ht
    rw [(hasDerivAt_cyclicCostPerInput hp2 (1 / cyclicConstant p) (by linarith [ht'.1])).deriv]
    exact (hm ⟨ht'.1, by linarith [ht'.2]⟩
      (by norm_num : (7 / 10 : ℝ) ∈ Icc (1 / 2 : ℝ) 1) ht'.2).trans_lt
      (cyclicCostSlope_seventy_neg hp)

theorem cyclic_maximizer_interval {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : t ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p t = cyclicConstant p) :
    t ∈ Ioo (7 / 10 : ℝ) 1 := by
  have hp2 : 2 < p := by linarith
  have hzero := cyclicCostPerInput_eq_zero_of_maximizer hp2 ht hmax
  refine ⟨?_, cyclic_maximizer_lt_one hp ht hmax⟩
  by_contra hbad
  have hlo : t ≤ (7 / 10 : ℝ) := le_of_not_gt hbad
  rcases lt_or_eq_of_le hlo with hlt | heq
  · have hc := cyclicCost_strictAnti_to_seventy hp ⟨ht.1, hlo⟩
      (by norm_num : (7 / 10 : ℝ) ∈ Icc (1 / 2 : ℝ) (7 / 10 : ℝ)) hlt
    have hn := cyclicCostPerInput_nonneg (p := p) hp2
      (by norm_num : (7 / 10 : ℝ) ∈ Icc (1 / 2 : ℝ) 2)
    linarith only [hc, hn, hzero]
  · subst t
    have hmin : IsMinOn (cyclicCostPerInput p (1 / cyclicConstant p))
        (Icc (1 / 2 : ℝ) 2) (7 / 10 : ℝ) := by
      intro u hu
      rw [hzero]
      exact cyclicCostPerInput_nonneg hp2 hu
    have hlocal := hmin.isLocalMin
      (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 7 / 10) (by norm_num : (7 / 10 : ℝ) < 2))
    have hz := hlocal.hasDerivAt_eq_zero
      (hasDerivAt_cyclicCostPerInput hp2 (1 / cyclicConstant p) (by norm_num : (0 : ℝ) < 7 / 10))
    linarith only [hz, cyclicCostSlope_seventy_neg hp]

theorem cyclic_maximizer_stationary {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : t ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p t = cyclicConstant p) :
    cyclicCostPerInput p (1 / cyclicConstant p) t = 0 ∧
      cyclicCostSlope p (1 / cyclicConstant p) t = 0 := by
  have hp2 : 2 < p := by linarith
  have hi := cyclic_maximizer_interval hp ht hmax
  have hzero := cyclicCostPerInput_eq_zero_of_maximizer hp2 ht hmax
  refine ⟨hzero, ?_⟩
  have hmin : IsMinOn (cyclicCostPerInput p (1 / cyclicConstant p)) (Icc (1 / 2 : ℝ) 2) t := by
    intro u hu
    rw [hzero]
    exact cyclicCostPerInput_nonneg hp2 hu
  have hlocal := hmin.isLocalMin (Icc_mem_nhds (by linarith [hi.1] : (1 / 2 : ℝ) < t)
    (by linarith [hi.2] : t < 2))
  exact hlocal.hasDerivAt_eq_zero
    (hasDerivAt_cyclicCostPerInput hp2 (1 / cyclicConstant p) (by linarith [hi.1]))

end HlawkaSchatten.AboveExponent.UpperRay
