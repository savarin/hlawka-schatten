/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.ColumnHeadCoordinates

/-!
# Simultaneous relabeling of the actual inputs and coordinates

The same permutation preserves actual sharp cost, every own norm and
all signed column labels. No exchange or optimizer premise is used.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem pair_vectors (X : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    stationarityPair X i = X (projectionNext i) + X (projectionPrev i) := by
  ext m
  change stationarityTotal X m - X i m = _
  fin_cases i <;> simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem pair_sum (p : ℝ) (X : Fin 3 → Fin 3 → ℝ) :
    (∑ i, lpNorm p (stationarityPair X i)) = pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) := by
  simp [Fin.sum_univ_three, pair_vectors, projectionNext, projectionPrev, pairSizeSum,
    add_comm, add_left_comm, add_assoc]

/-- Any simultaneous permutation gives actual sharp data with the exact original labels and own norms. -/
theorem SharpTriple.exists_reindexed {p : ℝ} (X : SharpTriple p) (e : Equiv.Perm (Fin 3)) :
    ∃ Y : SharpTriple p,
      (∀ i m, Y.inputs i m = X.inputs (e i) (e m)) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs (e i))) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs (e i))) ∧
      (∀ i m, Y.pairUnit i m = X.pairUnit (e i) (e m)) ∧
      (∀ m, stationarityTotal Y.inputs m = stationarityTotal X.inputs (e m)) ∧
      (∀ i m, Y.IsDColumn i m ↔ X.IsDColumn (e i) (e m)) ∧
      (∀ i m, Y.IsTColumn i m ↔ X.IsTColumn (e i) (e m)) := by
  let V : Fin 3 → Fin 3 → ℝ := fun i m => X.inputs (e i) (e m)
  have htotal : stationarityTotal V = stationarityTotal X.inputs ∘ e := by
    ext m
    simp only [stationarityTotal, Finset.sum_apply, Function.comp_apply, V]
    exact Equiv.sum_comp e (fun i => X.inputs i (e m))
  have hpair (i : Fin 3) : stationarityPair V i = stationarityPair X.inputs (e i) ∘ e := by
    ext m
    change stationarityTotal V m - V i m = stationarityTotal X.inputs (e m) - X.inputs (e i) (e m)
    rw [htotal]
    rfl
  have hi (i : Fin 3) : lpNorm p (V i) = lpNorm p (X.inputs (e i)) := by
    change lpNorm p (X.inputs (e i) ∘ e) = _
    exact lpNorm_comp_equiv p _ e
  have hb (i : Fin 3) : lpNorm p (stationarityPair V i) =
      lpNorm p (stationarityPair X.inputs (e i)) := by
    rw [hpair]
    exact lpNorm_comp_equiv p _ e
  have ht : lpNorm p (stationarityTotal V) = 1 := by
    rw [htotal, lpNorm_comp_equiv]
    exact X.total_one
  have hS : inputSizeSum (lpNorm p) (V 0) (V 1) (V 2) =
      inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) := by
    have hh : (∑ i : Fin 3, lpNorm p (V i)) = ∑ i : Fin 3, lpNorm p (X.inputs i) := by
      simp_rw [hi]
      exact Equiv.sum_comp e (fun i => lpNorm p (X.inputs i))
    simpa only [Fin.sum_univ_three, inputSizeSum] using hh
  have hP : pairSizeSum (lpNorm p) (V 0) (V 1) (V 2) =
      pairSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) := by
    rw [← pair_sum p V, ← pair_sum p X.inputs]
    simp_rw [hb]
    exact Equiv.sum_comp e (fun i => lpNorm p (stationarityPair X.inputs i))
  let Y : SharpTriple p := {
    inputs := V
    total_one := ht
    input_pos := fun i => by rw [hi]; exact X.input_pos _
    pair_pos := fun i => by rw [hb]; exact X.pair_pos _
    input_le_one := fun i => by rw [hi]; exact X.input_le_one _
    input_sum_gt_one := by rw [hS]; exact X.input_sum_gt_one
    cost_eq := by
      rw [hP, hS, ht]
      simpa only [X.total_one] using X.cost_eq }
  have hYi (i m : Fin 3) : Y.inputs i m = X.inputs (e i) (e m) := rfl
  have hYp (i m : Fin 3) : Y.pairUnit i m = X.pairUnit (e i) (e m) := by
    unfold SharpTriple.pairUnit
    rw [hb]
    change stationarityPair V i m / lpNorm p (stationarityPair X.inputs (e i)) = _
    rw [hpair]
    rfl
  have hYt (m : Fin 3) : stationarityTotal Y.inputs m = stationarityTotal X.inputs (e m) := by
    change stationarityTotal V m = _
    rw [htotal]
    rfl
  refine ⟨Y, hYi, hi, hb, hYp, hYt, ?_, ?_⟩
  · intro i m
    constructor
    · intro hd
      refine ⟨by simpa only [hYi] using hd.1, ?_⟩
      intro j hji
      have hj : e.symm j ≠ i := by intro hh; exact hji (by rw [← e.apply_symm_apply j, hh])
      simpa only [hYi, e.apply_symm_apply] using hd.2 (e.symm j) hj
    · intro hd
      refine ⟨by simpa only [hYi] using hd.1, ?_⟩
      intro j hji
      have hj : e j ≠ e i := fun hh => hji (e.injective hh)
      simpa only [hYi] using hd.2 (e j) hj
  · intro i m
    constructor
    · intro ht
      constructor
      · intro j
        simpa only [hYi, e.apply_symm_apply] using ht.1 (e.symm j)
      · intro j
        simpa only [hYp, e.apply_symm_apply] using ht.2 (e.symm j)
    · intro ht
      constructor
      · intro j
        simpa only [hYi] using ht.1 (e j)
      · intro j
        simpa only [hYp] using ht.2 (e j)

end HlawkaSchatten.AboveExponent
