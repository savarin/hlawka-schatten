/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.AllRow

/-!
# Vertex and transposition bounds with the original actual weights

The designated input is replaced by the negative total in a trial row.
The weights remain fixed; this is an evaluation of the same globally
nonnegative form, not an exchange of the attaining vector triple.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Geometry

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

private theorem scalarTotal_update (r : Fin 3 → ℝ) (k : Fin 3) :
    scalarTotal (Function.update r k (-scalarTotal r)) = -r k := by
  classical
  fin_cases k <;> simp [scalarTotal, Fin.sum_univ_three, Function.update] <;> ring

private theorem scalarPair_update (r : Fin 3 → ℝ) (k i : Fin 3) :
    scalarPair (Function.update r k (-scalarTotal r)) i =
      if i = k then scalarPair r k
      else if i = projectionNext k then -scalarPair r (projectionPrev k)
      else -scalarPair r (projectionNext k) := by
  classical
  fin_cases k <;> fin_cases i <;>
    simp [scalarPair, scalarTotal, projectionNext, projectionPrev,
      Fin.sum_univ_three, Function.update] <;> ring

private theorem rowForm_transposition_difference {n : ℕ} (p ell : ℝ)
    (X : Fin 3 → Fin n → ℝ) (r : Fin 3 → ℝ) (k : Fin 3) :
    rowForm p ell X (Function.update r k (-scalarTotal r)) - rowForm p ell X r =
      ((2 - ell) / lpNorm p (X k) ^ (p - 1) -
        ell / lpNorm p (stationarityTotal X) ^ (p - 1)) *
          (|scalarTotal r| ^ p - |r k| ^ p) -
      ((lpNorm p (stationarityPair X (projectionNext k)) ^ (p - 1))⁻¹ -
        (lpNorm p (stationarityPair X (projectionPrev k)) ^ (p - 1))⁻¹) *
          (|scalarPair r (projectionPrev k)| ^ p - |scalarPair r (projectionNext k)| ^ p) := by
  classical
  simp only [rowForm, scalarTotal_update, scalarPair_update]
  fin_cases k <;>
    simp [Fin.sum_univ_three, projectionNext, projectionPrev, Function.update,
      abs_neg, div_eq_mul_inv] <;> ring

private theorem scalarTotal_column {n : ℕ} (X : Fin 3 → Fin n → ℝ) (m : Fin n) :
    scalarTotal (fun i => X i m) = stationarityTotal X m := by
  simp [scalarTotal, stationarityTotal]

private theorem scalarPair_column {n : ℕ} (X : Fin 3 → Fin n → ℝ) (m : Fin n) (i : Fin 3) :
    scalarPair (fun j => X j m) i = stationarityPair X i m := by
  simp [scalarPair, stationarityPair, scalarTotal_column]

private theorem sum_power_eq_norm_power {n : ℕ} {p : ℝ} (hp : 0 < p) (v : Fin n → ℝ) :
    (∑ m, |v m| ^ p) = lpNorm p v ^ p := by
  simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm

/-- The scalar coordinate vertex bounds the two incident inverse pair weights. -/
theorem rowForm_vertex_cost_bound {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < lpNorm p (X i))
    (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X)) (k : Fin 3) :
    (lpNorm p (stationarityPair X (projectionNext k)) ^ (p - 1))⁻¹ +
      (lpNorm p (stationarityPair X (projectionPrev k)) ^ (p - 1))⁻¹ ≤
        (2 - ell) / lpNorm p (X k) ^ (p - 1) +
          ell / lpNorm p (stationarityTotal X) ^ (p - 1) := by
  classical
  have hpne : p ≠ 0 := by linarith
  have hh := rowForm_nonneg_of_cost_eq hp hcost X heq hx hb hw (Pi.single k 1)
  fin_cases k <;>
    simp [rowForm, scalarPair, scalarTotal, Fin.sum_univ_three, Pi.single_apply,
      projectionNext, projectionPrev, hpne, div_eq_mul_inv] at hh ⊢ <;> linarith

/-- Summed trial-row transposition retains the actual total scale and the original weights. -/
theorem rowForm_transposition_cost_bound {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < lpNorm p (X i))
    (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X)) (k : Fin 3) :
    ((lpNorm p (stationarityPair X (projectionNext k)) ^ (p - 1))⁻¹ -
      (lpNorm p (stationarityPair X (projectionPrev k)) ^ (p - 1))⁻¹) *
        (lpNorm p (stationarityPair X (projectionPrev k)) ^ p -
          lpNorm p (stationarityPair X (projectionNext k)) ^ p) ≤
      ((2 - ell) / lpNorm p (X k) ^ (p - 1) -
        ell / lpNorm p (stationarityTotal X) ^ (p - 1)) *
          (lpNorm p (stationarityTotal X) ^ p - lpNorm p (X k) ^ p) := by
  classical
  have hp0 : 0 < p := by linarith
  have hh : 0 ≤ ∑ m : Fin n,
      (rowForm p ell X (Function.update (fun i => X i m) k
        (-scalarTotal (fun i => X i m))) - rowForm p ell X (fun i => X i m)) := by
    apply Finset.sum_nonneg
    intro m _
    rw [rowForm_column_eq_zero hp hcost X heq hx hb hw m, sub_zero]
    exact rowForm_nonneg_of_cost_eq hp hcost X heq hx hb hw _
  simp only [rowForm_transposition_difference] at hh
  simp only [scalarTotal_column, scalarPair_column,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  rw [sum_power_eq_norm_power hp0 (stationarityTotal X),
    sum_power_eq_norm_power hp0 (X k),
    sum_power_eq_norm_power hp0 (stationarityPair X (projectionPrev k)),
    sum_power_eq_norm_power hp0 (stationarityPair X (projectionNext k))] at hh
  exact sub_nonneg.mp hh

end HlawkaSchatten.AboveExponent.Geometry
