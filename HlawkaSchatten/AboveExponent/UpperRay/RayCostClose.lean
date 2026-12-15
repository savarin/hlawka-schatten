/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.RayPhysicalEnergy
public import HlawkaSchatten.AboveExponent.Comparison.Costs
/-! # Literal original Q7 curvature interfaces and their proved forward-cost contraction -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- These are precisely the actual weighted curvature inequalities (4), never a contraction oracle. -/
structure RayCurvatureBounds (p mu F : ℝ) (X : SharpTriple p) (Y : Fin 3 → Fin 3 → ℝ)
    (u d r a gamma : ℝ) (k : Fin 3 → ℝ) : Prop where
  weight_nonneg : ∀ i, 0 ≤ k i
  weight_cap : ∀ i, k i ≤ (49 / 250 : ℝ)
  weight_budget : ∀ i, k i * (lpNorm p (X.inputs (projectionNext i)) +
    lpNorm p (X.inputs (projectionPrev i))) ≤ (143 / 500 : ℝ)
  input_bound : ∀ i,
    let E := projectionInputError X.inputs (fun j => lpNorm p (X.inputs j)) u d
    ((169 / 500 : ℝ) * (E i i) ^ 2 +
      (21 / 20 : ℝ) * ((E i (projectionNext i)) ^ 2 + (E i (projectionPrev i)) ^ 2)) /
        lpNorm p (X.inputs i) ≤ (2 - mu) * normSupportDefect p (X.inputs i) (Y i) / F
  total_bound : (39 / 100 : ℝ) * (∑ m, (projectionTotalError X.inputs a m - gamma) ^ 2) ≤
    mu * normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) / F
  pair_bound : ∀ i, normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i) / F ≤
    k i * ((projectionPairError X.inputs r i (projectionNext i)) ^ 2 +
      (projectionPairError X.inputs r i (projectionPrev i)) ^ 2)

theorem ray_forward_cost_nonneg {p mu F u d tau r a gamma : ℝ}
    (X : SharpTriple p) (Y : Fin 3 → Fin 3 → ℝ) (k : Fin 3 → ℝ)
    (hF : 0 < F) (hd : d = tau * u) (htau : tau + 2 * r = 1)
    (ht0 : (7 / 10 : ℝ) ≤ tau) (ht1 : tau ≤ 1)
    (hc : RayCurvatureBounds p mu F X Y u d r a gamma k) :
    0 ≤ comparisonForwardCost p mu X Y := by
  let n := fun i => lpNorm p (X.inputs i)
  let inputEnergy := fun i => (2 - mu) * normSupportDefect p (X.inputs i) (Y i) / F
  let totalEnergy := mu * normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) / F
  have he := ray_physical_energy X.inputs n k inputEnergy totalEnergy gamma hd htau ht0 ht1
    X.input_pos X.input_le_one hc.weight_nonneg hc.weight_cap hc.weight_budget
    hc.input_bound hc.total_bound
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun i hi => hc.pair_bound i)
  have hpaid : (∑ i, normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i) / F) ≤
      (∑ i, inputEnergy i) + totalEnergy := hp.trans he
  have hid : comparisonForwardCost p mu X Y / F =
      (∑ i, inputEnergy i) + totalEnergy -
        ∑ i, normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i) / F := by
    dsimp only [comparisonForwardCost, inputEnergy, totalEnergy]
    simp only [Fin.sum_univ_three]
    ring
  have hdiv : 0 ≤ comparisonForwardCost p mu X Y / F := by
    rw [hid]
    linarith only [hpaid]
  have hm := (le_div_iff₀ hF).mp hdiv
  simpa only [zero_mul] using hm

end HlawkaSchatten.AboveExponent.UpperRay
