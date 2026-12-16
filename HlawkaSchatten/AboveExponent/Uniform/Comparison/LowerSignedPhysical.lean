/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.LowerPhysicalEndpoints
public import HlawkaSchatten.AboveExponent.Uniform.Comparison.ReflectionPayment
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SignedReference

/-! The lower input payment applies to the original signed diagonal and includes zero entries. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem lower_trial_signed_input_physical {x n : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x))
    (hn : (19 / 50 : ℝ) ≤ n) (hn1 : n ≤ 1) (i : Fin 3) (X : Fin 3 → ℝ)
    (hdiag : X i ≤ 0) (hoff : ∀ j : Fin 3, j ≠ i → 0 ≤ X j)
    (hXp : powerSum (analysisValue Rows.loP x) X = 1) :
    uniformPhysicalPayment (analysisValue Rows.loP x) (2 - d.multiplier)
      (scalarReferenceTheta (analysisValue Rows.loP x) d.root (analysisValue MainRows.loV x))
      (scalarInputLength (analysisValue Rows.loP x) d.root) n
      (scalarInputPrices (scalarReferenceU (analysisValue Rows.loP x) d.root)
        (analysisValue MainRows.loMD x) (analysisValue MainRows.loMO x) i)
      X (scalarSignedInputUnit (analysisValue Rows.loP x) d.root i) := by
  have hX (j : Fin 3) : 0 ≤ reflectCoordinate i X j := by
    by_cases hj : j = i
    · subst j
      simpa only [reflectCoordinate, if_pos rfl, ite_true] using neg_nonneg.mpr hdiag
    · simpa only [reflectCoordinate, if_neg hj] using hoff j hj
  have hRp : powerSum (analysisValue Rows.loP x) (reflectCoordinate i X) = 1 := by
    rw [reflectCoordinate_powerSum]
    exact hXp
  apply (uniformPhysicalPayment_reflect _ _ _ _ _ i _ X _).mp
  simpa only [scalarSignedInputUnit, reflectCoordinate_involutive] using
    lower_trial_input_physical hx d hn hn1 i (reflectCoordinate i X) hX hRp

end HlawkaSchatten.AboveExponent.Uniform
