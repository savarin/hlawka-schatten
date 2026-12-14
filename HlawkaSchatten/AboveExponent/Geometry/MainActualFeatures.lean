/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.MainSupportAffine

/-!
# One actual feature array for original vertex combinations

The primal vertex scores are combined on the SAME actual coordinates.
No vertex is interpreted as a new sharp triple or independent profile.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def SharpTriple.mainFeatures {p : ℝ} (Y : SharpTriple p)
    (j : Fin 4) (i : Fin 3) : ℝ :=
  ![Y.columnTotalRatio i i, Y.columnAbsRatio i i 0, Y.columnAbsRatio i i 1,
    if i = 2 then -Y.columnAbsRatio i i 2 else Y.columnAbsRatio i i 2] j

noncomputable def SharpTriple.mainBonusFeatures {p : ℝ} (Y : SharpTriple p) : Fin 4 → ℝ :=
  ![∑ i, min 1 (Y.columnTotalRatio i i ^ p), ∑ i, min 1 (Y.columnAbsRatio i i 0 ^ p),
    ∑ i, min 1 (Y.columnAbsRatio i i 1 ^ p),
    min 1 (Y.columnAbsRatio 0 0 2 ^ p) + min 1 (Y.columnAbsRatio 1 1 2 ^ p)]

/-- The SAME actual capped support is exactly its fixed primal feature functional. -/
theorem SharpTriple.main_feature_value_identity {p : ℝ} (Y : SharpTriple p)
    (theta : Fin 3 → ℝ) (e : Fin 4 → ℝ) (u : ℝ) :
    mainFeatureValue (mainSupportCoefficient (fun j => lpNorm p (Y.inputs j)) theta u)
      Y.mainFeatures e Y.mainBonusFeatures = Y.mainTActualScore theta e u := by
  unfold mainFeatureValue
  rw [Fintype.sum_prod_type]
  simp [SharpTriple.mainFeatures, SharpTriple.mainBonusFeatures, mainSupportCoefficient,
    SharpTriple.mainTActualScore, SharpTriple.mainColumnLinearScore,
    SharpTriple.mainTRowBonus, Fin.sum_univ_three, Fin.sum_univ_four]
  <;> ring

/-- Exact original vertex combination with one fixed theta and one SAME actual feature array. -/
theorem SharpTriple.main_actual_vertex_identity {p : ℝ} {ι : Type*} [Fintype ι]
    (Y : SharpTriple p) (w : ι → ℝ) (n : ι → Fin 3 → ℝ) (u : ι → ℝ)
    (e : ι → Fin 4 → ℝ) (theta : Fin 3 → ℝ)
    (hw : (∑ v, w v) = 1) (hn : ∀ j, lpNorm p (Y.inputs j) = ∑ v, w v * n v j) :
    Y.mainTActualScore theta (fun j => ∑ v, w v * e v j) (∑ v, w v * u v) =
      ∑ v, w v * mainFeatureValue (mainSupportCoefficient (n v) theta (u v))
        Y.mainFeatures (e v) Y.mainBonusFeatures := by
  rw [← Y.main_feature_value_identity theta (fun j => ∑ v, w v * e v j) (∑ v, w v * u v)]
  have hnorm : (fun j => lpNorm p (Y.inputs j)) = fun j => ∑ v, w v * n v j := by
    funext j
    exact hn j
  rw [hnorm]
  exact mainFeatureValue_coefficients_mix w n u theta e Y.mainFeatures Y.mainBonusFeatures hw

end HlawkaSchatten.AboveExponent
