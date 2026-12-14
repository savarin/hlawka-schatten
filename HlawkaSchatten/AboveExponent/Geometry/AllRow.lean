/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.Stationarity
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The scalar form obtained by appending one coordinate

The new parameter is the added power mass. Its scalar norm extension
has a genuine derivative at zero whenever the original vector is nonzero.
The global cost in the enlarged dimension makes its right derivative
nonnegative. No derivative of the singular root parameter is used.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Geometry

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology

/-- The sum of the three entries of a scalar row. -/
noncomputable def scalarTotal (r : Fin 3 → ℝ) : ℝ := ∑ i, r i

/-- The scalar pair opposite an input. -/
noncomputable def scalarPair (r : Fin 3 → ℝ) (i : Fin 3) : ℝ := scalarTotal r - r i

/-- Append a scalar entry with the prescribed power-mass parameter. -/
noncomputable def appendedCoordinate {n : ℕ} (p : ℝ) (v : Fin n → ℝ) (a t : ℝ) :
    Fin (n + 1) → ℝ := Fin.cons (t ^ (1 / p) * a) v

/-- The scalar extension of an actual vector norm. -/
noncomputable def appendedNorm (p N a t : ℝ) : ℝ := (N ^ p + t * |a| ^ p) ^ (1 / p)

/-- The actual-norm scalar form, retaining the denominator of the total. -/
noncomputable def rowForm {n : ℕ} (p ell : ℝ) (X : Fin 3 → Fin n → ℝ)
    (r : Fin 3 → ℝ) : ℝ :=
  (2 - ell) * (∑ i, |r i| ^ p / lpNorm p (X i) ^ (p - 1)) +
    ell * (|scalarTotal r| ^ p / lpNorm p (stationarityTotal X) ^ (p - 1)) -
      ∑ i, |scalarPair r i| ^ p / lpNorm p (stationarityPair X i) ^ (p - 1)

/-- The appended actual norm equals its power-mass extension, including zero mass. -/
theorem lpNorm_appendedCoordinate {n : ℕ} {p : ℝ} (hp : 2 < p)
    (v : Fin n → ℝ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lpNorm p (appendedCoordinate p v a t) = appendedNorm p (lpNorm p v) a t := by
  have hp0 : 0 < p := by linarith
  have hv : (∑ j, |v j| ^ p) = lpNorm p v ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp0 v).symm
  change ((∑ j, ‖appendedCoordinate p v a t j‖ ^ p) ^ (1 / p)) = _
  unfold appendedCoordinate
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht _),
    Real.mul_rpow (Real.rpow_nonneg ht _) (abs_nonneg a), ← Real.rpow_mul ht,
    one_div_mul_cancel hp0.ne', Real.rpow_one, hv]
  unfold appendedNorm
  congr 1
  ring

/-- Differentiate the positive-base extension, not the root of the mass parameter. -/
theorem hasDerivAt_appendedNorm {n : ℕ} {p : ℝ} (hp : 2 < p)
    (v : Fin n → ℝ) (a : ℝ) (hv : 0 < lpNorm p v) :
    HasDerivAt (fun t : ℝ => appendedNorm p (lpNorm p v) a t)
      (|a| ^ p / (p * lpNorm p v ^ (p - 1))) 0 := by
  have hp0 : 0 < p := by linarith
  have hroot : (lpNorm p v ^ p) ^ (1 / p - 1) = (lpNorm p v ^ (p - 1))⁻¹ := by
    rw [← powerSum_eq_lpNorm_rpow hp0]
    exact powerSum_root_pred hp0 v
  have hd := (((hasDerivAt_id (0 : ℝ)).mul_const (|a| ^ p)).const_add
    (lpNorm p v ^ p)).rpow_const (p := 1 / p)
      (Or.inl (by simpa only [id_eq, zero_mul, add_zero] using
        (Real.rpow_pos_of_pos hv p).ne'))
  simp only [id_eq, one_mul, zero_mul, add_zero, hroot] at hd
  convert! hd using 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem appendedNorm_lpNorm_zero {n : ℕ} {p : ℝ} (hp : 0 < p)
    (v : Fin n → ℝ) (a : ℝ) : appendedNorm p (lpNorm p v) a 0 = lpNorm p v := by
  rw [appendedNorm, zero_mul, add_zero, ← Real.rpow_mul (lpNorm_nonneg p v),
    mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem stationarityTotal_eq_three {n : ℕ} (X : Fin 3 → Fin n → ℝ) :
    stationarityTotal X = X 0 + X 1 + X 2 := Fin.sum_univ_three _

private theorem inputSizeSum_eq_sum {n : ℕ} (p : ℝ) (X : Fin 3 → Fin n → ℝ) :
    inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) = ∑ i, lpNorm p (X i) := by
  simp only [inputSizeSum, Fin.sum_univ_three]

private theorem pairSizeSum_eq_sum {n : ℕ} (p : ℝ) (X : Fin 3 → Fin n → ℝ) :
    pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      ∑ i, lpNorm p (stationarityPair X i) := by
  have h0 : stationarityPair X 0 = X 1 + X 2 := by
    rw [stationarityPair, stationarityTotal_eq_three]
    module
  have h1 : stationarityPair X 1 = X 0 + X 2 := by
    rw [stationarityPair, stationarityTotal_eq_three]
    module
  have h2 : stationarityPair X 2 = X 0 + X 1 := by
    rw [stationarityPair, stationarityTotal_eq_three]
    module
  simp only [pairSizeSum, Fin.sum_univ_three, h0, h1, h2]
  ring

private theorem appendedCoordinate_total {n : ℕ} (p t : ℝ)
    (X : Fin 3 → Fin n → ℝ) (r : Fin 3 → ℝ) :
    stationarityTotal (fun i => appendedCoordinate p (X i) (r i) t) =
      appendedCoordinate p (stationarityTotal X) (scalarTotal r) t := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [stationarityTotal, scalarTotal, appendedCoordinate, Finset.mul_sum]
  · simp [stationarityTotal, appendedCoordinate]

private theorem appendedCoordinate_pair {n : ℕ} (p t : ℝ)
    (X : Fin 3 → Fin n → ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    stationarityPair (fun j => appendedCoordinate p (X j) (r j) t) i =
      appendedCoordinate p (stationarityPair X i) (scalarPair r i) t := by
  rw [stationarityPair, appendedCoordinate_total]
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [appendedCoordinate, scalarPair, mul_sub]
  · simp [appendedCoordinate, stationarityPair]

private noncomputable def rowExtensionCost {n : ℕ} (p ell : ℝ)
    (X : Fin 3 → Fin n → ℝ) (r : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (2 - ell) * (∑ i, appendedNorm p (lpNorm p (X i)) (r i) t) +
    ell * appendedNorm p (lpNorm p (stationarityTotal X)) (scalarTotal r) t -
      ∑ i, appendedNorm p (lpNorm p (stationarityPair X i)) (scalarPair r i) t

private theorem hasDerivAt_rowExtensionCost {n : ℕ} {p : ℝ} (hp : 2 < p) (ell : ℝ)
    (X : Fin 3 → Fin n → ℝ) (r : Fin 3 → ℝ)
    (hx : ∀ i, 0 < lpNorm p (X i)) (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X)) :
    HasDerivAt (rowExtensionCost p ell X r) (rowForm p ell X r / p) 0 := by
  have hi (i : Fin 3) := hasDerivAt_appendedNorm hp (X i) (r i) (hx i)
  have ht := hasDerivAt_appendedNorm hp (stationarityTotal X) (scalarTotal r) hw
  have hj (i : Fin 3) :=
    hasDerivAt_appendedNorm hp (stationarityPair X i) (scalarPair r i) (hb i)
  have hh := (((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)).const_mul
    (2 - ell)).add (ht.const_mul ell)).sub
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hj i))
  convert! hh using 1
  simp only [rowForm, Fin.sum_univ_three, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Global cost in the enlarged dimension gives the form for every real scalar row. -/
theorem rowForm_nonneg_of_cost_eq {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < lpNorm p (X i)) (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X)) (r : Fin 3 → ℝ) :
    0 ≤ rowForm p ell X r := by
  have hp0 : 0 < p := by linarith
  have hzero : rowExtensionCost p ell X r 0 = 0 := by
    simp only [rowExtensionCost, appendedNorm_lpNorm_zero hp0]
    rw [inputSizeSum_eq_sum, pairSizeSum_eq_sum] at heq
    linarith [heq]
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ rowExtensionCost p ell X r t := by
    let V := fun i => appendedCoordinate p (X i) (r i) t
    have hh := hcost (V 0) (V 1) (V 2)
    rw [inputSizeSum_eq_sum p V, pairSizeSum_eq_sum p V,
      ← stationarityTotal_eq_three V] at hh
    dsimp only [V] at hh
    simp only [appendedCoordinate_total, appendedCoordinate_pair,
      lpNorm_appendedCoordinate hp _ _ ht] at hh
    unfold rowExtensionCost
    linarith [hh]
  have hd := hasDerivAt_rowExtensionCost hp ell X r hx hb hw
  have hq : 0 ≤ rowForm p ell X r / p := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    simpa only [zero_add, hzero, sub_zero, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr ht0.le) (hnonneg t ht0.le)
  simpa only [zero_mul] using (le_div_iff₀ hp0).mp hq

private theorem norm_power_row_sum {n : ℕ} {p : ℝ} (hp : 0 < p)
    (v : Fin n → ℝ) (hv : 0 < lpNorm p v) :
    (∑ m, |v m| ^ p / lpNorm p v ^ (p - 1)) = lpNorm p v := by
  rw [← Finset.sum_div]
  have he : (∑ m, |v m| ^ p) = lpNorm p v ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [he, ← Real.rpow_sub hv, show p - (p - 1) = 1 by ring, Real.rpow_one]

private theorem scalarTotal_column {n : ℕ} (X : Fin 3 → Fin n → ℝ) (m : Fin n) :
    scalarTotal (fun i => X i m) = stationarityTotal X m := by
  simp [scalarTotal, stationarityTotal]

private theorem scalarPair_column {n : ℕ} (X : Fin 3 → Fin n → ℝ) (m : Fin n) (i : Fin 3) :
    scalarPair (fun j => X j m) i = stationarityPair X i m := by
  simp [scalarPair, stationarityPair, scalarTotal_column]

private theorem sum_rowForm_eq_cost {n : ℕ} {p : ℝ} (hp : 0 < p) (ell : ℝ)
    (X : Fin 3 → Fin n → ℝ)
    (hx : ∀ i, 0 < lpNorm p (X i)) (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X)) :
    (∑ m, rowForm p ell X (fun i => X i m)) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X) - pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) := by
  have hi : (∑ m, ∑ i, |X i m| ^ p / lpNorm p (X i) ^ (p - 1)) =
      ∑ i, lpNorm p (X i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => norm_power_row_sum hp (X i) (hx i)
  have ht := norm_power_row_sum hp (stationarityTotal X) hw
  have hj : (∑ m, ∑ i, |stationarityPair X i m| ^ p /
      lpNorm p (stationarityPair X i) ^ (p - 1)) =
      ∑ i, lpNorm p (stationarityPair X i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => norm_power_row_sum hp (stationarityPair X i) (hb i)
  simp only [rowForm, scalarTotal_column, scalarPair_column, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hi, ht, hj, inputSizeSum_eq_sum, pairSizeSum_eq_sum]

/-- Every original coordinate is a zero of the globally nonnegative scalar form. -/
theorem rowForm_column_eq_zero {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < lpNorm p (X i)) (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X)) (m : Fin n) :
    rowForm p ell X (fun i => X i m) = 0 := by
  have hp0 : 0 < p := by linarith
  have hsum : (∑ k, rowForm p ell X (fun i => X i k)) = 0 := by
    rw [sum_rowForm_eq_cost hp0 ell X hx hb hw]
    linarith [heq]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    rowForm_nonneg_of_cost_eq hp hcost X heq hx hb hw (fun i => X i k))).mp hsum m
      (Finset.mem_univ m)

end HlawkaSchatten.AboveExponent.Geometry
