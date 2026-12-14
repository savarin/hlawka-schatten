/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.PositiveOptimizer
public import HlawkaSchatten.AboveExponent.Geometry.Stationarity

/-!
# Actual normalized sharp data

The global cost bound makes the total a largest quartet member at any
attaining triple. The record below contains actual lengths and equality;
its existence and stationarity have no localization or cyclic premise.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Multiplication uses only a genuinely positive quotient denominator. -/
theorem cost_eq_of_gapQuotient_eq {p ell : ℝ} (x y z : Fin 3 → ℝ)
    (hD : 0 < tripleGap (lpNorm p) x y z) (hq : gapQuotient p x y z = ell) :
    pairSizeSum (lpNorm p) x y z =
      (2 - ell) * inputSizeSum (lpNorm p) x y z + ell * lpNorm p (x + y + z) := by
  have he := (div_eq_iff hD.ne').mp hq
  rw [pairGapSum_eq_cost, tripleGap_eq_cost] at he
  nlinarith only [he]

private theorem first_input_le_total {p ell : ℝ} (hell : ell < 1)
    (hcost : ∀ a b c : Fin 3 → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (x y z : Fin 3 → ℝ)
    (heq : pairSizeSum (lpNorm p) x y z =
      (2 - ell) * inputSizeSum (lpNorm p) x y z + ell * lpNorm p (x + y + z)) :
    lpNorm p x ≤ lpNorm p (x + y + z) := by
  let w := x + y + z
  have hxy : -w + y = -(x + z) := by dsimp [w]; abel
  have hxz : -w + z = -(x + y) := by dsimp [w]; abel
  have ht : -w + y + z = -x := by dsimp [w]; abel
  have hnew := hcost (-w) y z
  unfold pairSizeSum inputSizeSum at hnew
  rw [ht] at hnew
  simp only [hxy, hxz, lpNorm_neg] at hnew
  unfold pairSizeSum inputSizeSum at heq
  by_contra h
  have hlt : lpNorm p (x + y + z) < lpNorm p x := lt_of_not_ge h
  have hprod := mul_pos (sub_pos.mpr hell) (sub_pos.mpr hlt)
  dsimp [w] at hnew
  nlinarith only [hnew, heq, hprod]

/-- At actual equality the total is a largest member, without choosing an omission. -/
theorem input_norms_le_total_of_cost_eq {p ell : ℝ} (hp : 1 < p) (hell : ell < 1)
    (hcost : ∀ a b c : Fin 3 → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (x y z : Fin 3 → ℝ)
    (heq : pairSizeSum (lpNorm p) x y z =
      (2 - ell) * inputSizeSum (lpNorm p) x y z + ell * lpNorm p (x + y + z)) :
    lpNorm p x ≤ lpNorm p (x + y + z) ∧
      lpNorm p y ≤ lpNorm p (x + y + z) ∧ lpNorm p z ≤ lpNorm p (x + y + z) := by
  have hx := first_input_le_total hell hcost x y z heq
  have hyEq : pairSizeSum (lpNorm p) y x z =
      (2 - ell) * inputSizeSum (lpNorm p) y x z + ell * lpNorm p (y + x + z) := by
    simpa only [pairSizeSum, inputSizeSum, add_comm, add_left_comm, add_assoc] using heq
  have hzEq : pairSizeSum (lpNorm p) z x y =
      (2 - ell) * inputSizeSum (lpNorm p) z x y + ell * lpNorm p (z + x + y) := by
    simpa only [pairSizeSum, inputSizeSum, add_comm, add_left_comm, add_assoc] using heq
  have hy := first_input_le_total hell hcost y x z hyEq
  have hz := first_input_le_total hell hcost z x y hzEq
  have _hp0 : 0 < p := zero_lt_one.trans hp
  exact ⟨hx, by simpa only [add_comm, add_left_comm, add_assoc] using hy,
    by simpa only [add_comm, add_left_comm, add_assoc] using hz⟩

/-- Actual total-one sharp data, without a cyclic-admissibility or localization premise. -/
structure SharpTriple (p : ℝ) where
  inputs : Fin 3 → Fin 3 → ℝ
  total_one : lpNorm p (stationarityTotal inputs) = 1
  input_pos : ∀ i, 0 < lpNorm p (inputs i)
  pair_pos : ∀ i, 0 < lpNorm p (stationarityPair inputs i)
  input_le_one : ∀ i, lpNorm p (inputs i) ≤ 1
  input_sum_gt_one : 1 < inputSizeSum (lpNorm p) (inputs 0) (inputs 1) (inputs 2)
  cost_eq : pairSizeSum (lpNorm p) (inputs 0) (inputs 1) (inputs 2) =
    (2 - sharpReciprocal p) * inputSizeSum (lpNorm p) (inputs 0) (inputs 1) (inputs 2) +
      sharpReciprocal p * lpNorm p (stationarityTotal inputs)

/-- Such data exist at every finite exponent strictly above the critical exponent. -/
theorem sharpTriple_nonempty {p : ℝ} (hp : criticalExponent < p) : Nonempty (SharpTriple p) := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  obtain ⟨x, y, z, hT, hD, hq, hx, hy, hz, hxy, hxz, hyz⟩ :=
    sharpReciprocal_attained_total_one hp
  have heq := cost_eq_of_gapQuotient_eq x y z hD hq
  have hbound := input_norms_le_total_of_cost_eq hp1 (sharpReciprocal_pos_and_lt_one hp).2
    (sharpReciprocal_cost_fin_three hp1) x y z heq
  have hnx : lpNorm p x ≤ 1 := by simpa only [hT] using hbound.1
  have hny : lpNorm p y ≤ 1 := by simpa only [hT] using hbound.2.1
  have hnz : lpNorm p z ≤ 1 := by simpa only [hT] using hbound.2.2
  let X : Fin 3 → Fin 3 → ℝ := ![x, y, z]
  have ht : stationarityTotal X = x + y + z := by
    simp [stationarityTotal, Fin.sum_univ_three, X]
  have hb0 : stationarityPair X 0 = y + z := by rw [stationarityPair, ht]; dsimp [X]; abel
  have hb1 : stationarityPair X 1 = x + z := by rw [stationarityPair, ht]; dsimp [X]; abel
  have hb2 : stationarityPair X 2 = x + y := by rw [stationarityPair, ht]; dsimp [X]; abel
  refine ⟨⟨X, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [ht]
    exact hT
  · intro i
    fin_cases i
    · simpa [X] using hx
    · simpa [X] using hy
    · simpa [X] using hz
  · intro i
    fin_cases i
    · change 0 < lpNorm p (stationarityPair X 0)
      rw [hb0]
      exact hyz
    · change 0 < lpNorm p (stationarityPair X 1)
      rw [hb1]
      exact hxz
    · change 0 < lpNorm p (stationarityPair X 2)
      rw [hb2]
      exact hxy
  · intro i
    fin_cases i
    · simpa [X] using hnx
    · simpa [X] using hny
    · simpa [X] using hnz
  · have hs : 1 < inputSizeSum (lpNorm p) x y z := by
      rw [tripleGap_eq_cost, hT] at hD
      linarith
    simpa [X] using hs
  · simpa [X, stationarityTotal, Fin.sum_univ_three] using heq

/-- All premises of normalized coordinate stationarity are discharged by actual sharp data. -/
theorem SharpTriple.stationarity {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (i m : Fin 3) :
    (2 - sharpReciprocal p) * powerGradient p (X.inputs i m / lpNorm p (X.inputs i)) =
      powerGradient p (stationarityPair X.inputs (projectionNext i) m /
        lpNorm p (stationarityPair X.inputs (projectionNext i))) +
      powerGradient p (stationarityPair X.inputs (projectionPrev i) m /
        lpNorm p (stationarityPair X.inputs (projectionPrev i))) -
      sharpReciprocal p * powerGradient p (stationarityTotal X.inputs m) := by
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith
  have hw : 0 < lpNorm p (stationarityTotal X.inputs) := by rw [X.total_one]; norm_num
  have h := cost_stationarity_coordinates hp2 (sharpReciprocal_cost_fin_three hp1)
    X.inputs X.cost_eq X.input_pos X.pair_pos hw i m
  simpa only [X.total_one, div_one] using h

end HlawkaSchatten.AboveExponent
