/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.SharpData
public import Mathlib.Tactic.Ring

/-!
# Affine comparison at actual sharp data

The reciprocal is fixed at the actual optimizer. Changing only the cost
coefficient gives exact residual and linear identities, without continuation.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def comparisonResidual (p mu : ℝ) (X : SharpTriple p) : ℝ :=
  (2 - mu) * inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) +
    mu * lpNorm p (stationarityTotal X.inputs) -
      pairSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)

noncomputable def comparisonLinear (p mu : ℝ) (X : SharpTriple p)
    (Y : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ m,
    ((2 - mu) * powerGradient p (X.inputs i m / lpNorm p (X.inputs i)) +
      mu * powerGradient p (stationarityTotal X.inputs m) -
      powerGradient p (stationarityPair X.inputs (projectionNext i) m /
        lpNorm p (stationarityPair X.inputs (projectionNext i))) -
      powerGradient p (stationarityPair X.inputs (projectionPrev i) m /
        lpNorm p (stationarityPair X.inputs (projectionPrev i)))) * Y i m

noncomputable def comparisonAlignment (p : ℝ) (X : SharpTriple p)
    (Y : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (∑ i, ∑ m, powerGradient p (X.inputs i m / lpNorm p (X.inputs i)) * Y i m) -
    ∑ m, powerGradient p (stationarityTotal X.inputs m) * stationarityTotal Y m

theorem sharpTriple_comparison_affine {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (mu : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    comparisonResidual p mu X = -(mu - sharpReciprocal p) *
      (inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1) ∧
    comparisonLinear p mu X Y = -(mu - sharpReciprocal p) * comparisonAlignment p X Y := by
  constructor
  · unfold comparisonResidual
    rw [X.cost_eq]
    simp only [X.total_one]
    ring
  · have hcoefficient (i m : Fin 3) :
        (2 - mu) * powerGradient p (X.inputs i m / lpNorm p (X.inputs i)) +
          mu * powerGradient p (stationarityTotal X.inputs m) -
          powerGradient p (stationarityPair X.inputs (projectionNext i) m /
            lpNorm p (stationarityPair X.inputs (projectionNext i))) -
          powerGradient p (stationarityPair X.inputs (projectionPrev i) m /
            lpNorm p (stationarityPair X.inputs (projectionPrev i))) =
        (sharpReciprocal p - mu) *
          (powerGradient p (X.inputs i m / lpNorm p (X.inputs i)) -
            powerGradient p (stationarityTotal X.inputs m)) := by
      have hs := X.stationarity hp i m
      nlinarith only [hs]
    unfold comparisonLinear
    simp_rw [hcoefficient]
    unfold comparisonAlignment
    simp only [stationarityTotal, Fin.sum_univ_three, Finset.sum_apply]
    ring

end HlawkaSchatten.AboveExponent
