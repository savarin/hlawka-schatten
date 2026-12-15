module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicLowerCurvatureV2
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicMaximumLowerHalfV2
public import Mathlib.Analysis.Convex.Deriv

/-! Strict lower-half convexity and uniqueness of the actual cyclic maximizer. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Set

theorem cyclicCost_strictConvex_lower {p ell : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hell : ell ≤ (639 / 1000 : ℝ)) :
    StrictConvexOn ℝ (Icc (1 / 2 : ℝ) 1) (cyclicCostPerInput p ell) := by
  have hp2 : 2 < p := by linarith
  have hs : StrictMonoOn (cyclicCostSlope p ell) (Icc (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (1 / 2 : ℝ) 1)
    · intro t ht
      exact (hasDerivAt_cyclicCostSlope hp2 ell (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Icc (1 / 2 : ℝ) 1 := interior_subset ht
      rw [(hasDerivAt_cyclicCostSlope hp2 ell (by linarith [ht'.1])).deriv]
      exact cyclicCostCurvature_pos_lower hp hell ht'.1 ht'.2
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc (1 / 2 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_cyclicCostPerInput hp2 ell (by linarith [ht.1])).continuousAt.continuousWithinAt
  · intro a ha b hb hab
    have ha' : a ∈ Icc (1 / 2 : ℝ) 1 := interior_subset ha
    have hb' : b ∈ Icc (1 / 2 : ℝ) 1 := interior_subset hb
    rw [(hasDerivAt_cyclicCostPerInput hp2 ell (by linarith [ha'.1])).deriv,
      (hasDerivAt_cyclicCostPerInput hp2 ell (by linarith [hb'.1])).deriv]
    exact hs ha' hb' hab

theorem cyclic_maximizer_unique {p a b : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ha : a ∈ Icc (1 / 2 : ℝ) 2) (hb : b ∈ Icc (1 / 2 : ℝ) 2)
    (haK : cyclicRatio p a = cyclicConstant p) (hbK : cyclicRatio p b = cyclicConstant p) :
    a = b := by
  have hp2 : 2 < p := by linarith
  have ha1 := (cyclic_maximizer_lt_one hp ha haK).le
  have hb1 := (cyclic_maximizer_lt_one hp hb hbK).le
  have hza := cyclicCostPerInput_eq_zero_of_maximizer hp2 ha haK
  have hzb := cyclicCostPerInput_eq_zero_of_maximizer hp2 hb hbK
  have hminA : IsMinOn (cyclicCostPerInput p (1 / cyclicConstant p)) (Icc (1 / 2 : ℝ) 1) a := by
    intro t ht
    rw [hza]
    exact cyclicCostPerInput_nonneg hp2 ⟨ht.1, by linarith [ht.2]⟩
  have hminB : IsMinOn (cyclicCostPerInput p (1 / cyclicConstant p)) (Icc (1 / 2 : ℝ) 1) b := by
    intro t ht
    rw [hzb]
    exact cyclicCostPerInput_nonneg hp2 ⟨ht.1, by linarith [ht.2]⟩
  exact (cyclicCost_strictConvex_lower hp (FixedTrial.inverse_cyclic_bounds hp).2.le).eq_of_isMinOn
    hminA hminB ⟨ha.1, ha1⟩ ⟨hb.1, hb1⟩

end HlawkaSchatten.AboveExponent.UpperRay
