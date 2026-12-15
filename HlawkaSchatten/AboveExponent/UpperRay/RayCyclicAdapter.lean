/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.RayCostClose
public import HlawkaSchatten.AboveExponent.UpperRay.SharpBase
public import HlawkaSchatten.AboveExponent.Comparison.GlobalClose
/-! # Original Q1 conditional upper-ray close from the actual cyclic jet and Q7 curvature -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

/-- Reference scales may be supplied in either exact equivalent normalization; all curvature fields stay literal. -/
theorem ray_reciprocal_lower_of_curvature {p mu tau F u a gamma : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (X : SharpTriple p) (k : Fin 3 → ℝ)
    (ht0 : (7 / 10 : ℝ) ≤ tau) (ht1 : tau < 1) (hF : 0 < F)
    (hcost : cyclicCostPerInput p mu tau = 0) (hslope : cyclicCostSlope p mu tau = 0)
    (hc : RayCurvatureBounds p mu F X (cyclicReference p tau)
      u (tau * u) ((1 - tau) / 2) a gamma k) : mu ≤ sharpReciprocal p := by
  have hp2 : 2 < p := by linarith only [hp]
  have ht : tau ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith only [ht0], ht1⟩
  have hf := ray_forward_cost_nonneg X (cyclicReference p tau) k hF
    (rfl : tau * u = tau * u) (by ring : tau + 2 * ((1 - tau) / 2) = 1) ht0 ht1.le hc
  have hstationary := cyclicReference_stationarity hp2 mu ht hcost hslope
  have hident := (sharpTriple_comparison_cost_identities (upper_ray_above_critical hp)
    X mu (cyclicReference p tau) hstationary).1
  have haffine := (sharpTriple_comparison_affine (upper_ray_above_critical hp)
    X mu (cyclicReference p tau)).1
  rw [hident, haffine] at hf
  by_contra hn
  have hpositive := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) (sub_pos.mpr X.input_sum_gt_one)
  nlinarith only [hf, hpositive]

/-- Conditional ONLY on the actual cyclic jet and the six original Q7 curvature fields, not cost/contraction. -/
theorem ray_hlawka_of_original_curvature {p mu tau F gamma : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (X : SharpTriple p) (k : Fin 3 → ℝ)
    (hmu : 0 < mu) (ht0 : (7 / 10 : ℝ) ≤ tau) (ht1 : tau < 1) (hF : 0 < F)
    (hcost : cyclicCostPerInput p mu tau = 0) (hslope : cyclicCostSlope p mu tau = 0)
    (hc : RayCurvatureBounds p mu F X (cyclicReference p tau)
      ((2 + tau ^ p) ^ (-(1 / p))) (tau * ((2 + tau ^ p) ^ (-(1 / p))))
      ((1 - tau) / 2) ((3 : ℝ) ^ (-(1 / p))) gamma k)
    {ι : Type*} [Fintype ι] :
    HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) (cyclicConstant p) := by
  have hclose := ray_reciprocal_lower_of_curvature hp X k ht0 ht1 hF hcost hslope hc
  exact cyclic_hlawka_of_cost_zero_trial (upper_ray_above_critical hp) hmu
    ⟨by linarith only [ht0], by linarith only [ht1]⟩ hcost hclose

end HlawkaSchatten.AboveExponent.UpperRay
