/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Comparison.Affine

/-!
# Forward and reverse support costs

The identities here are algebraic. The conditional closing theorem still
requires the reference stationarity, equality, positive bracket and curvature.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def normSupportDefect (p : ℝ) (v y : Fin 3 → ℝ) : ℝ :=
  lpNorm p v - ∑ m, powerGradient p (y m / lpNorm p y) * v m

noncomputable def comparisonForwardCost (p mu : ℝ) (X : SharpTriple p)
    (Y : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (2 - mu) * (∑ i, normSupportDefect p (X.inputs i) (Y i)) +
    mu * normSupportDefect p (stationarityTotal X.inputs) (stationarityTotal Y) -
      ∑ i, normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i)

noncomputable def comparisonReverseCost (p mu : ℝ) (X : SharpTriple p)
    (Y : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (2 - mu) * (∑ i, normSupportDefect p (Y i) (X.inputs i)) +
    mu * normSupportDefect p (stationarityTotal Y) (stationarityTotal X.inputs) -
      ∑ i, normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i)

private noncomputable def targetCost (p mu : ℝ) (Z : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (2 - mu) * (∑ i, lpNorm p (Z i)) + mu * lpNorm p (stationarityTotal Z) -
    ∑ i, lpNorm p (stationarityPair Z i)

private noncomputable def supportCost (p mu : ℝ) (Z Y : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (2 - mu) * (∑ i, normSupportDefect p (Z i) (Y i)) +
    mu * normSupportDefect p (stationarityTotal Z) (stationarityTotal Y) -
      ∑ i, normSupportDefect p (stationarityPair Z i) (stationarityPair Y i)

private noncomputable def supportGradient (p mu : ℝ) (Y : Fin 3 → Fin 3 → ℝ)
    (i m : Fin 3) : ℝ :=
  (2 - mu) * powerGradient p (Y i m / lpNorm p (Y i)) +
    mu * powerGradient p (stationarityTotal Y m / lpNorm p (stationarityTotal Y)) -
      powerGradient p (stationarityPair Y (projectionNext i) m /
        lpNorm p (stationarityPair Y (projectionNext i))) -
      powerGradient p (stationarityPair Y (projectionPrev i) m /
        lpNorm p (stationarityPair Y (projectionPrev i)))

private theorem pair_norm_sum (p : ℝ) (Z : Fin 3 → Fin 3 → ℝ) :
    (∑ i, lpNorm p (stationarityPair Z i)) =
      pairSizeSum (lpNorm p) (Z 0) (Z 1) (Z 2) := by
  have h0 : stationarityPair Z 0 = Z 1 + Z 2 := by
    unfold stationarityPair stationarityTotal
    simp only [Fin.sum_univ_three]
    abel
  have h1 : stationarityPair Z 1 = Z 0 + Z 2 := by
    unfold stationarityPair stationarityTotal
    simp only [Fin.sum_univ_three]
    abel
  have h2 : stationarityPair Z 2 = Z 0 + Z 1 := by
    unfold stationarityPair stationarityTotal
    simp only [Fin.sum_univ_three]
    abel
  rw [Fin.sum_univ_three, h0, h1, h2]
  unfold pairSizeSum
  ring

private theorem targetCost_eq (p mu : ℝ) (Z : Fin 3 → Fin 3 → ℝ) :
    targetCost p mu Z =
      (2 - mu) * inputSizeSum (lpNorm p) (Z 0) (Z 1) (Z 2) +
        mu * lpNorm p (stationarityTotal Z) - pairSizeSum (lpNorm p) (Z 0) (Z 1) (Z 2) := by
  unfold targetCost
  rw [pair_norm_sum]
  simp only [Fin.sum_univ_three, inputSizeSum]

private theorem supportCost_expand (p mu : ℝ) (Z Y : Fin 3 → Fin 3 → ℝ) :
    supportCost p mu Z Y = targetCost p mu Z -
      ∑ i, ∑ m, supportGradient p mu Y i m * Z i m := by
  unfold supportCost normSupportDefect targetCost supportGradient
  simp only [stationarityPair, stationarityTotal, Fin.sum_univ_three, Finset.sum_apply,
    Pi.sub_apply, Pi.add_apply]
  norm_num [projectionNext, projectionPrev]
  ring

theorem sharpTriple_comparison_cost_identities {p : ℝ} (_hp : criticalExponent < p)
    (X : SharpTriple p) (mu : ℝ) (Y : Fin 3 → Fin 3 → ℝ)
    (hY : ∀ i m : Fin 3,
      (2 - mu) * powerGradient p (Y i m / lpNorm p (Y i)) +
        mu * powerGradient p (stationarityTotal Y m / lpNorm p (stationarityTotal Y)) =
      powerGradient p (stationarityPair Y (projectionNext i) m /
        lpNorm p (stationarityPair Y (projectionNext i))) +
      powerGradient p (stationarityPair Y (projectionPrev i) m /
        lpNorm p (stationarityPair Y (projectionPrev i)))) :
    comparisonForwardCost p mu X Y = comparisonResidual p mu X ∧
      comparisonReverseCost p mu X Y =
        ((2 - mu) * inputSizeSum (lpNorm p) (Y 0) (Y 1) (Y 2) +
          mu * lpNorm p (stationarityTotal Y) -
            pairSizeSum (lpNorm p) (Y 0) (Y 1) (Y 2)) - comparisonLinear p mu X Y := by
  have hz : (∑ i, ∑ m, supportGradient p mu Y i m * X.inputs i m) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro m _
    have he : supportGradient p mu Y i m = 0 := by
      unfold supportGradient
      nlinarith only [hY i m]
    rw [he, zero_mul]
  change supportCost p mu X.inputs Y = comparisonResidual p mu X ∧
    supportCost p mu Y X.inputs = _
  constructor
  · rw [supportCost_expand, hz, sub_zero, targetCost_eq]
    rfl
  · rw [supportCost_expand, targetCost_eq]
    congr 1
    unfold supportGradient comparisonLinear
    rw [X.total_one]
    simp only [div_one]

theorem sharpTriple_comparison_close {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (mu theta : ℝ) (Y : Fin 3 → Fin 3 → ℝ)
    (hY : ∀ i m : Fin 3,
      (2 - mu) * powerGradient p (Y i m / lpNorm p (Y i)) +
        mu * powerGradient p (stationarityTotal Y m / lpNorm p (stationarityTotal Y)) =
      powerGradient p (stationarityPair Y (projectionNext i) m /
        lpNorm p (stationarityPair Y (projectionNext i))) +
      powerGradient p (stationarityPair Y (projectionPrev i) m /
        lpNorm p (stationarityPair Y (projectionPrev i))))
    (hYeq : pairSizeSum (lpNorm p) (Y 0) (Y 1) (Y 2) =
      (2 - mu) * inputSizeSum (lpNorm p) (Y 0) (Y 1) (Y 2) +
        mu * lpNorm p (stationarityTotal Y))
    (hpositive : 0 <
      inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1 +
        theta * comparisonAlignment p X Y)
    (hcurvature : 0 ≤ comparisonForwardCost p mu X Y - theta * comparisonReverseCost p mu X Y) :
    mu ≤ sharpReciprocal p := by
  obtain ⟨hf, hr⟩ := sharpTriple_comparison_cost_identities hp X mu Y hY
  have hYzero : (2 - mu) * inputSizeSum (lpNorm p) (Y 0) (Y 1) (Y 2) +
      mu * lpNorm p (stationarityTotal Y) - pairSizeSum (lpNorm p) (Y 0) (Y 1) (Y 2) = 0 := by
    rw [hYeq]
    ring
  rw [hYzero, zero_sub] at hr
  have ha := sharpTriple_comparison_affine hp X mu Y
  rw [hf, hr, ha.1, ha.2] at hcurvature
  by_contra h
  have hd : 0 < mu - sharpReciprocal p := sub_pos.mpr (lt_of_not_ge h)
  have hnegative := mul_pos hd hpositive
  nlinarith only [hcurvature, hnegative]

end HlawkaSchatten.AboveExponent
