/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.NonzeroMembers
public import HlawkaSchatten.AboveExponent.Reduction.PlaneColumn

/-!
# Nonzero scalar members of an actual sharp triple

The actual global cost supplies all rows and their column zeros. Plane
Hlawka rules out an all-zero column before the generic scalar exclusion
is used. No row, Hessian or plane statement is a caller assumption.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Every input entry and total entry of an actual sharp triple is nonzero. -/
theorem SharpTriple.scalar_members_ne_zero {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) :
    (∀ i m : Fin 3, X.inputs i m ≠ 0) ∧
      ∀ m : Fin 3, stationarityTotal X.inputs m ≠ 0 := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hcost (a b c : Fin 4 → ℝ) : pairSizeSum (lpNorm p) a b c ≤
      (2 - sharpReciprocal p) * inputSizeSum (lpNorm p) a b c +
        sharpReciprocal p * lpNorm p (a + b + c) :=
    cost_bound_of_fin_three hp1 hl.1 hl.2 (sharpReciprocal_cost_fin_three hp1) a b c
  have hw : 0 < lpNorm p (stationarityTotal X.inputs) := by
    rw [X.total_one]
    norm_num
  have hrow (r : Fin 3 → ℝ) : 0 ≤ rowForm p (sharpReciprocal p) X.inputs r :=
    rowForm_nonneg_of_cost_eq hp2 hcost X.inputs X.cost_eq X.input_pos X.pair_pos hw r
  have hz (m : Fin 3) : rowForm p (sharpReciprocal p) X.inputs (fun i => X.inputs i m) = 0 :=
    rowForm_column_eq_zero hp2 hcost X.inputs X.cost_eq X.input_pos X.pair_pos hw m
  have hr (m : Fin 3) : (fun i => X.inputs i m) ≠ 0 := by
    obtain ⟨i, hi⟩ := SharpTriple.column_nonzero hp X m
    intro h
    exact hi (congrFun h i)
  have hm (m : Fin 3) : (∀ i : Fin 3, X.inputs i m ≠ 0) ∧
      scalarTotal (fun i => X.inputs i m) ≠ 0 :=
    rowForm_nonzero_members_of_zero hp2 hl.1 (by linarith [hl.2]) X.inputs
      X.input_pos X.pair_pos hw hrow (fun i => X.inputs i m) (hz m) (hr m)
  refine ⟨fun i m => (hm m).1 i, ?_⟩
  intro m
  simpa [scalarTotal, stationarityTotal] using (hm m).2

end HlawkaSchatten.AboveExponent
