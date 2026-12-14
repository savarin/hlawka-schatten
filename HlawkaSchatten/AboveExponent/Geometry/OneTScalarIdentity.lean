/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.OneTInterlacing

/-!
# The actual two-sided cost identity

Every scalar feature is defined from one actual sharp triple. In particular
the pair deficits and the positive-column features share their own norms.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem pair_entries {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    stationarityPair Y.inputs i m =
      Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m := by
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  have ht : stationarityTotal Y.inputs m = ∑ r, Y.inputs r m := by
    simp only [stationarityTotal, Finset.sum_apply]
  rw [ht, sum_cyclic (fun r => Y.inputs r m) i]
  ring

private theorem unit_product {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    lpNorm p (Y.inputs i) * Y.inputUnit i m = Y.inputs i m := by
  unfold SharpTriple.inputUnit
  rw [mul_div_cancel₀ _ (Y.input_pos i).ne']

private theorem pair_sum {p : ℝ} (Y : SharpTriple p) :
    (∑ i, lpNorm p (stationarityPair Y.inputs i)) =
      pairSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) := by
  have hv (i : Fin 3) : stationarityPair Y.inputs i =
      Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by ext m; exact pair_entries Y i m
  simp [Fin.sum_univ_three, hv, projectionNext, projectionPrev, pairSizeSum,
    add_comm, add_left_comm, add_assoc]

/-- The cost residual couples both actual pair deficits to the same actual positive-column entries. -/
theorem SharpTriple.one_t_cost_identity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k : Fin 3) (hw : 0 < stationarityTotal Y.inputs k)
    (hT : Y.IsTColumn k k) :
    let l := sharpReciprocal p
    let alpha := (2 - l) ^ (1 / (p - 1))
    let eta := l ^ (1 / (p - 1))
    let K := (2 - l) ^ (p / (p - 1))
    let L := l ^ (p / (p - 1))
    let a := lpNorm p (Y.inputs (projectionNext k))
    let b := lpNorm p (Y.inputs (projectionPrev k))
    let m := lpNorm p (Y.inputs k)
    let P := alpha * lpNorm p (stationarityPair Y.inputs (projectionNext k))
    let Q := alpha * lpNorm p (stationarityPair Y.inputs (projectionPrev k))
    let z := alpha * Y.inputUnit k k / (eta * stationarityTotal Y.inputs k)
    let t := alpha * Y.inputUnit (projectionPrev k) k / (eta * stationarityTotal Y.inputs k)
    let t' := alpha * Y.inputUnit (projectionNext k) k / (eta * stationarityTotal Y.inputs k)
    let X := alpha * Y.inputUnit (projectionNext k) k / Y.pairUnit k k
    let Z := alpha * Y.inputUnit (projectionPrev k) k / Y.pairUnit k k
    m * (L * (1 - z) - (K + L - 2)) =
      b * (L * (t - Z) + (1 - L) * (1 - Z) + (K + L - 2)) + (b + m - P) +
        a * (L * (t' - X) + (1 - L) * (1 - X) + (K + L - 2)) + (a + m - Q) := by
  dsimp only
  let l := sharpReciprocal p
  let A := 2 - l
  let alpha := A ^ (1 / (p - 1))
  let eta := l ^ (1 / (p - 1))
  let K := A ^ (p / (p - 1))
  let L := l ^ (p / (p - 1))
  let a := lpNorm p (Y.inputs (projectionNext k))
  let b := lpNorm p (Y.inputs (projectionPrev k))
  let m := lpNorm p (Y.inputs k)
  let P := alpha * lpNorm p (stationarityPair Y.inputs (projectionNext k))
  let Q := alpha * lpNorm p (stationarityPair Y.inputs (projectionPrev k))
  let E := alpha * lpNorm p (stationarityPair Y.inputs k)
  let c := alpha / eta
  let z := alpha * Y.inputUnit k k / (eta * stationarityTotal Y.inputs k)
  let t := alpha * Y.inputUnit (projectionPrev k) k / (eta * stationarityTotal Y.inputs k)
  let t' := alpha * Y.inputUnit (projectionNext k) k / (eta * stationarityTotal Y.inputs k)
  let X := alpha * Y.inputUnit (projectionNext k) k / Y.pairUnit k k
  let Z := alpha * Y.inputUnit (projectionPrev k) k / Y.pairUnit k k
  change m * (L * (1 - z) - (K + L - 2)) =
      b * (L * (t - Z) + (1 - L) * (1 - Z) + (K + L - 2)) + (b + m - P) +
        a * (L * (t' - X) + (1 - L) * (1 - X) + (K + L - 2)) + (a + m - Q)
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent.trans hp]
  have hl : 0 < l := (sharpReciprocal_pos_and_lt_one hp).1
  have hA : 0 < A := by dsimp only [A]; linarith only [(sharpReciprocal_pos_and_lt_one hp).2]
  have heta : 0 < eta := Real.rpow_pos_of_pos hl _
  have hpow : p / (p - 1) = 1 + 1 / (p - 1) := by field_simp [hs.ne']; ring
  have hK : K = A * alpha := by dsimp only [K, alpha]; rw [hpow, Real.rpow_add hA, Real.rpow_one]
  have hL : L = l * eta := by dsimp only [L, eta]; rw [hpow, Real.rpow_add hl, Real.rpow_one]
  have hLc : L * c = l * alpha := by rw [hL]; dsimp only [c]; field_simp [heta.ne']
  have htotal : stationarityTotal Y.inputs k =
      b * Y.inputUnit (projectionPrev k) k + a * Y.inputUnit (projectionNext k) k +
        m * Y.inputUnit k k := by
    dsimp only [a, b, m]
    rw [unit_product, unit_product, unit_product]
    have ht : stationarityTotal Y.inputs k = ∑ j, Y.inputs j k := by
      simp only [stationarityTotal, Finset.sum_apply]
    rw [ht, sum_cyclic (fun j => Y.inputs j k) k]
    ring
  have ht : c = b * t + a * t' + m * z := by
    dsimp only [c, t, t', z]
    field_simp [heta.ne', hw.ne']
    linear_combination alpha * htotal
  have hhead : 0 < Y.pairUnit k k := by
    unfold SharpTriple.pairUnit
    apply div_pos _ (Y.pair_pos k)
    rw [pair_entries]
    exact add_pos (hT.1 _) (hT.1 _)
  have hentry : Y.pairUnit k k * lpNorm p (stationarityPair Y.inputs k) =
      b * Y.inputUnit (projectionPrev k) k + a * Y.inputUnit (projectionNext k) k := by
    unfold SharpTriple.pairUnit
    rw [div_mul_cancel₀ _ (Y.pair_pos k).ne', pair_entries]
    dsimp only [a, b]
    rw [unit_product, unit_product]
    ring
  have hpairs : E = b * Z + a * X := by
    dsimp only [E, Z, X]
    field_simp [hhead.ne']
    linear_combination alpha * hentry
  have hglobal : lpNorm p (stationarityPair Y.inputs (projectionNext k)) +
        lpNorm p (stationarityPair Y.inputs (projectionPrev k)) + lpNorm p (stationarityPair Y.inputs k) =
      A * (a + b + m) + l := by
    have hh := Y.cost_eq
    rw [Y.total_one] at hh
    have hpairsum := pair_sum Y
    rw [sum_cyclic (fun i => lpNorm p (stationarityPair Y.inputs i)) k] at hpairsum
    have hinput : inputSizeSum (lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) = a + b + m := by
      dsimp only [a, b, m]
      have hi := sum_cyclic (fun i => lpNorm p (Y.inputs i)) k
      simp only [Fin.sum_univ_three, inputSizeSum] at hi ⊢
      linarith only [hi]
    rw [hinput] at hh
    dsimp only [A, l]
    nlinarith only [hh, hpairsum]
  have hcost : P + Q + E = K * (a + b + m) + L * c := by
    dsimp only [P, Q, E]
    rw [hK, hLc]
    linear_combination alpha * hglobal
  linear_combination L * ht + hcost - hpairs

end HlawkaSchatten.AboveExponent
