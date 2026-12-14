/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.SharpNonzeroMembers
public import HlawkaSchatten.AboveExponent.Geometry.PairFloor
public import HlawkaSchatten.DiagonalConstruction.Coordinates

/-!
# Actual pair floors and coordinate orientation

The incident pair bounds use the original actual reciprocal and record.
Signed coordinate permutations preserve that record and all its lengths.
Nonzero actual total entries then allow a strictly positive orientation.
No input label or cyclic-reference property is assumed or constructed.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- The generic incident pair bounds hold at the same actual sharp triple. -/
theorem SharpTriple.pair_weight_bounds {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (k : Fin 3) :
    (lpNorm p (stationarityPair X.inputs (projectionNext k)) ^ (p - 1))⁻¹ ≤
      (2 - sharpReciprocal p) / lpNorm p (X.inputs k) ^ (p - 1) ∧
    (lpNorm p (stationarityPair X.inputs (projectionPrev k)) ^ (p - 1))⁻¹ ≤
      (2 - sharpReciprocal p) / lpNorm p (X.inputs k) ^ (p - 1) := by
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
  have hn (i : Fin 3) : lpNorm p (X.inputs i) ≤ lpNorm p (stationarityTotal X.inputs) := by
    rw [X.total_one]
    exact X.input_le_one i
  exact rowForm_pair_weight_bound hp2 hl.1 hl.2 hcost X.inputs X.cost_eq
    X.input_pos X.pair_pos hw hn k

/-- Both other input lengths give the floor of an actual complementary pair. -/
theorem SharpTriple.pair_length_floor {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (i : Fin 3) :
    max (lpNorm p (X.inputs (projectionNext i))) (lpNorm p (X.inputs (projectionPrev i))) /
      (2 - sharpReciprocal p) ^ (1 / (p - 1)) ≤ lpNorm p (stationarityPair X.inputs i) := by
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
  have hn (j : Fin 3) : lpNorm p (X.inputs j) ≤ lpNorm p (stationarityTotal X.inputs) := by
    rw [X.total_one]
    exact X.input_le_one j
  exact rowForm_pair_length_floor hp2 hl.1 hl.2 hcost X.inputs X.cost_eq
    X.input_pos X.pair_pos hw hn i

private theorem total_orient (X : Fin 3 → Fin 3 → ℝ)
    (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) :
    stationarityTotal (fun i => orient e sgn (X i)) = orient e sgn (stationarityTotal X) := by
  simp only [stationarityTotal, Fin.sum_univ_three, orient_add]

private theorem pair_orient (X : Fin 3 → Fin 3 → ℝ)
    (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (i : Fin 3) :
    stationarityPair (fun j => orient e sgn (X j)) i = orient e sgn (stationarityPair X i) := by
  unfold stationarityPair
  rw [total_orient]
  ext m
  simp only [orient, Pi.sub_apply, mul_sub]

/-- Any unit coordinate signs and coordinate permutation preserve actual sharp data. -/
theorem SharpTriple.exists_oriented {p : ℝ} (X : SharpTriple p)
    (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (hs : ∀ m, |sgn m| = 1) :
    ∃ Y : SharpTriple p,
      (∀ i, Y.inputs i = orient e sgn (X.inputs i)) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs i)) ∧
      stationarityTotal Y.inputs = orient e sgn (stationarityTotal X.inputs) := by
  let V : Fin 3 → Fin 3 → ℝ := fun i => orient e sgn (X.inputs i)
  have hi (i : Fin 3) : lpNorm p (V i) = lpNorm p (X.inputs i) :=
    lpNorm_orient p e sgn (X.inputs i) hs
  have hb (i : Fin 3) :
      lpNorm p (stationarityPair V i) = lpNorm p (stationarityPair X.inputs i) := by
    change lpNorm p (stationarityPair (fun j => orient e sgn (X.inputs j)) i) = _
    rw [pair_orient]
    exact lpNorm_orient p e sgn (stationarityPair X.inputs i) hs
  have ht : lpNorm p (stationarityTotal V) = lpNorm p (stationarityTotal X.inputs) := by
    change lpNorm p (stationarityTotal (fun i => orient e sgn (X.inputs i))) = _
    rw [total_orient]
    exact lpNorm_orient p e sgn (stationarityTotal X.inputs) hs
  have hS : inputSizeSum (lpNorm p) (V 0) (V 1) (V 2) =
      inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) := by
    unfold inputSizeSum
    rw [hi 0, hi 1, hi 2]
  have hP : pairSizeSum (lpNorm p) (V 0) (V 1) (V 2) =
      pairSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) := by
    dsimp only [V]
    simp only [pairSizeSum, ← orient_add, lpNorm_orient p e sgn _ hs]
  let Y : SharpTriple p := {
    inputs := V
    total_one := ht.trans X.total_one
    input_pos := fun i => by rw [hi i]; exact X.input_pos i
    pair_pos := fun i => by rw [hb i]; exact X.pair_pos i
    input_le_one := fun i => by rw [hi i]; exact X.input_le_one i
    input_sum_gt_one := by rw [hS]; exact X.input_sum_gt_one
    cost_eq := by rw [hP, hS, ht]; exact X.cost_eq }
  exact ⟨Y, (fun _ => rfl), hi, hb, total_orient X.inputs e sgn⟩

/-- Actual nonzero total entries admit a positive orientation without a sign hypothesis. -/
theorem SharpTriple.exists_positive_total_orientation {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) :
    ∃ (sgn : Fin 3 → ℝ) (Y : SharpTriple p),
      (∀ m, sgn m = 1 ∨ sgn m = -1) ∧
      (∀ i m, Y.inputs i m = sgn m * X.inputs i m) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ m, stationarityTotal Y.inputs m = sgn m * stationarityTotal X.inputs m) ∧
      ∀ m, 0 < stationarityTotal Y.inputs m := by
  classical
  let sgn : Fin 3 → ℝ := fun m => if 0 < stationarityTotal X.inputs m then 1 else -1
  have hs (m : Fin 3) : |sgn m| = 1 := by
    dsimp only [sgn]
    split_ifs <;> norm_num
  have hsign (m : Fin 3) : sgn m = 1 ∨ sgn m = -1 := by
    dsimp only [sgn]
    split_ifs <;> simp
  obtain ⟨Y, hY, hn, hb, ht⟩ :=
    SharpTriple.exists_oriented X (Equiv.refl (Fin 3)) sgn hs
  have hne := (SharpTriple.scalar_members_ne_zero hp X).2
  refine ⟨sgn, Y, hsign, ?_, hn, hb, ?_, ?_⟩
  · intro i m
    rw [hY i]
    rfl
  · intro m
    rw [ht]
    rfl
  · intro m
    rw [ht]
    change 0 < sgn m * stationarityTotal X.inputs m
    by_cases hw : 0 < stationarityTotal X.inputs m
    · simpa only [sgn, if_pos hw, one_mul] using hw
    · have hwneg : stationarityTotal X.inputs m < 0 :=
        (lt_or_gt_of_ne (hne m)).resolve_right hw
      simpa only [sgn, if_neg hw, neg_one_mul] using neg_pos.mpr hwneg

end HlawkaSchatten.AboveExponent
