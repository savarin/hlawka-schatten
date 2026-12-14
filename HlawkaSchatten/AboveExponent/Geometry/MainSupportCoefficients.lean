/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.MainSupportLower

/-!
# Original actual MAIN supported coefficients

The literal row coefficients equal the common original actual score,
including the extra T input coefficient and its negative diagonal.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def mainSupportCoefficient (n theta : Fin 3 → ℝ) (u : ℝ)
    (j : Fin 4) (i : Fin 3) : ℝ :=
  ![theta i, n 0 * (if i = 0 then theta i else 1 - theta i),
    n 1 * (if i = 1 then theta i else 1 - theta i),
    n 2 * (if i = 2 then theta i else 1 - theta i) + u] j

/-- The original supported coefficients have their actual required signs on the whole closed domain. -/
theorem mainSupportCoefficient_nonneg (n theta : Fin 3 → ℝ) (u : ℝ)
    (hn : ∀ j, 0 ≤ n j) (htheta : ∀ i, theta i ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (j : Fin 4) (i : Fin 3) : 0 ≤ mainSupportCoefficient n theta u j i := by
  have ht := htheta i
  have hm (k : Fin 3) : 0 ≤ if i = k then theta i else 1 - theta i := by
    split_ifs
    · exact ht.1
    · exact sub_nonneg.mpr ht.2
  fin_cases j
  · change 0 ≤ theta i
    exact ht.1
  · change 0 ≤ n 0 * (if i = 0 then theta i else 1 - theta i)
    exact mul_nonneg (hn 0) (hm 0)
  · change 0 ≤ n 1 * (if i = 1 then theta i else 1 - theta i)
    exact mul_nonneg (hn 1) (hm 1)
  · change 0 ≤ n 2 * (if i = 2 then theta i else 1 - theta i) + u
    exact add_nonneg (mul_nonneg (hn 2) (hm 2)) hu

noncomputable def SharpTriple.mainColumnSupportedScore {p : ℝ} (Y : SharpTriple p)
    (theta : Fin 3 → ℝ) (e : Fin 4 → ℝ) (u : ℝ) (i : Fin 3) : ℝ :=
  let C := mainSupportCoefficient (fun j => lpNorm p (Y.inputs j)) theta u
  C 0 i * Y.columnTotalRatio i i + e 0 * min 1 (Y.columnTotalRatio i i ^ p) +
    ∑ j : Fin 3, (C j.succ i *
      (if i = 2 ∧ j = 2 then -Y.columnAbsRatio i i j else Y.columnAbsRatio i i j) +
        (if i = 2 ∧ j = 2 then 0 else e j.succ * min 1 (Y.columnAbsRatio i i j ^ p)))

/-- The original literal coefficient score is exactly the SAME actual support before projection. -/
theorem SharpTriple.main_supported_score_identity {p : ℝ} (Y : SharpTriple p)
    (theta : Fin 3 → ℝ) (e : Fin 4 → ℝ) (u : ℝ) :
    (∑ i, Y.mainColumnSupportedScore theta e u i) = Y.mainTActualScore theta e u := by
  simp [SharpTriple.mainColumnSupportedScore, mainSupportCoefficient, SharpTriple.mainTActualScore,
    SharpTriple.mainColumnLinearScore, SharpTriple.mainTRowBonus, Fin.sum_univ_three]
  <;> ring

end HlawkaSchatten.AboveExponent
