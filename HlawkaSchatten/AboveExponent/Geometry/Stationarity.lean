/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import HlawkaSchatten.AboveExponent.Foundation.Defs
public import HlawkaSchatten.AboveExponent.Geometry.Projection
public import HlawkaSchatten.DiagonalConstruction.NormHessian
public import HlawkaSchatten.ScalarBregman
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Module

/-!
# First variation of an everywhere valid reciprocal cost

The coefficient stays fixed while the three inputs vary. Equality in an
all-triples bound gives a genuine minimum. Positive whole-vector norms
permit differentiation; individual scalar coordinates may vanish.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Geometry

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The actual sum of the three input vectors. -/
noncomputable def stationarityTotal (X : Fin 3 → ι → ℝ) : ι → ℝ := ∑ j, X j

/-- The actual pair opposite an input. -/
noncomputable def stationarityPair (X : Fin 3 → ι → ℝ) (j : Fin 3) : ι → ℝ :=
  stationarityTotal X - X j

/-- A norm derivative pairs with the power gradient of the actual unit vector. -/
theorem normSlope_eq_unitGradient {p : ℝ} (hp : 2 < p) (v h : ι → ℝ)
    (hv : 0 < lpNorm p v) :
    normSlope p v h = ∑ m, powerGradient p (v m / lpNorm p v) * h m := by
  have hp0 : 0 < p := by linarith
  have hn : 0 < lpNorm p v ^ (p - 1) := Real.rpow_pos_of_pos hv _
  have hg (m : ι) : powerGradient p (v m / lpNorm p v) =
      (lpNorm p v ^ (p - 1))⁻¹ * powerGradient p (v m) := by
    have hs := powerGradient_mul_of_pos p (v m / lpNorm p v) hv
    rw [mul_div_cancel₀ _ hv.ne'] at hs
    calc
      powerGradient p (v m / lpNorm p v) =
          ((lpNorm p v ^ (p - 1))⁻¹ * lpNorm p v ^ (p - 1)) *
            powerGradient p (v m / lpNorm p v) := by rw [inv_mul_cancel₀ hn.ne', one_mul]
      _ = (lpNorm p v ^ (p - 1))⁻¹ *
          (lpNorm p v ^ (p - 1) * powerGradient p (v m / lpNorm p v)) := by ring
      _ = (lpNorm p v ^ (p - 1))⁻¹ * powerGradient p (v m) := by rw [← hs]
  unfold normSlope
  rw [powerSum_root_pred hp0]
  unfold powerPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [hg]
  unfold powerGradient
  ring

omit [Fintype ι] in
private theorem stationarityPair_zero (X : Fin 3 → ι → ℝ) :
    stationarityPair X 0 = X 1 + X 2 := by
  unfold stationarityPair stationarityTotal
  rw [Fin.sum_univ_three]
  module

omit [Fintype ι] in
private theorem stationarityPair_one (X : Fin 3 → ι → ℝ) :
    stationarityPair X 1 = X 0 + X 2 := by
  unfold stationarityPair stationarityTotal
  rw [Fin.sum_univ_three]
  module

omit [Fintype ι] in
private theorem stationarityPair_two (X : Fin 3 → ι → ℝ) :
    stationarityPair X 2 = X 0 + X 1 := by
  unfold stationarityPair stationarityTotal
  rw [Fin.sum_univ_three]
  module

omit [Fintype ι] in
private theorem stationarityTotal_line (X H : Fin 3 → ι → ℝ) (t : ℝ) :
    stationarityTotal (X + t • H) = stationarityTotal X + t • stationarityTotal H := by
  simp [stationarityTotal, Finset.sum_add_distrib, Finset.smul_sum]

omit [Fintype ι] in
private theorem stationarityPair_line (X H : Fin 3 → ι → ℝ) (t : ℝ) (j : Fin 3) :
    stationarityPair (X + t • H) j = stationarityPair X j + t • stationarityPair H j := by
  rw [stationarityPair, stationarityTotal_line]
  change stationarityTotal X + t • stationarityTotal H - (X j + t • H j) = _
  unfold stationarityPair
  module

private noncomputable def stationarityCost (p ell : ℝ) (X : Fin 3 → ι → ℝ) : ℝ :=
  (2 - ell) * (∑ j, lpNorm p (X j)) + ell * lpNorm p (stationarityTotal X) -
    ∑ j, lpNorm p (stationarityPair X j)

private noncomputable def stationaritySlope (p ell : ℝ) (X H : Fin 3 → ι → ℝ) : ℝ :=
  (2 - ell) * (∑ j, normSlope p (X j) (H j)) +
    ell * normSlope p (stationarityTotal X) (stationarityTotal H) -
      ∑ j, normSlope p (stationarityPair X j) (stationarityPair H j)

private theorem stationarityCost_eq (p ell : ℝ) (X : Fin 3 → ι → ℝ) :
    stationarityCost p ell X =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X) - pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) := by
  simp only [stationarityCost, Fin.sum_univ_three, stationarityPair_zero,
    stationarityPair_one, stationarityPair_two, inputSizeSum, pairSizeSum]
  ring

private theorem vector_ne_zero_of_norm_pos {p : ℝ} (hp : 0 < p) {v : ι → ℝ}
    (hv : 0 < lpNorm p v) : v ≠ 0 := by
  intro he
  have hz : lpNorm p v = 0 := by rw [he, lpNorm_zero hp]
  exact hv.ne' hz

private theorem hasDerivAt_stationarityCost {p : ℝ} (hp : 2 < p) (ell : ℝ)
    (X H : Fin 3 → ι → ℝ) (hx : ∀ j, 0 < lpNorm p (X j))
    (hb : ∀ j, 0 < lpNorm p (stationarityPair X j))
    (hw : 0 < lpNorm p (stationarityTotal X)) :
    HasDerivAt (fun t : ℝ => stationarityCost p ell (X + t • H))
      (stationaritySlope p ell X H) 0 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hi (j : Fin 3) : HasDerivAt (fun t : ℝ => lpNorm p (X j + t • H j))
      (normSlope p (X j) (H j)) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_lpNorm_line hp1 (X j) (H j) 0
      (by simpa only [zero_smul, add_zero] using vector_ne_zero_of_norm_pos hp0 (hx j))
  have ht : HasDerivAt
      (fun t : ℝ => lpNorm p (stationarityTotal X + t • stationarityTotal H))
      (normSlope p (stationarityTotal X) (stationarityTotal H)) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_lpNorm_line hp1 (stationarityTotal X) (stationarityTotal H) 0
        (by simpa only [zero_smul, add_zero] using vector_ne_zero_of_norm_pos hp0 hw)
  have hj (j : Fin 3) : HasDerivAt
      (fun t : ℝ => lpNorm p (stationarityPair X j + t • stationarityPair H j))
      (normSlope p (stationarityPair X j) (stationarityPair H j)) 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_lpNorm_line hp1 (stationarityPair X j) (stationarityPair H j) 0
        (by simpa only [zero_smul, add_zero] using vector_ne_zero_of_norm_pos hp0 (hb j))
  have hh := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hi j)).const_mul
    (2 - ell)).add (ht.const_mul ell)).sub
      (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hj j))
  convert! hh using 1
  funext t
  simp only [stationarityCost, stationarityTotal_line, stationarityPair_line,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply]

private theorem stationaritySlope_eq_zero {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : ι → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (X H : Fin 3 → ι → ℝ)
    (heq : pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X))
    (hx : ∀ j, 0 < lpNorm p (X j)) (hb : ∀ j, 0 < lpNorm p (stationarityPair X j))
    (hw : 0 < lpNorm p (stationarityTotal X)) : stationaritySlope p ell X H = 0 := by
  let F := fun t : ℝ => stationarityCost p ell (X + t • H)
  have hzero : F 0 = 0 := by
    simp only [F, zero_smul, add_zero, stationarityCost_eq]
    linarith [heq]
  have hnonneg (t : ℝ) : 0 ≤ F t := by
    have hh := hcost ((X + t • H) 0) ((X + t • H) 1) ((X + t • H) 2)
    have he : stationarityTotal (X + t • H) =
        (X + t • H) 0 + (X + t • H) 1 + (X + t • H) 2 := by
      exact Fin.sum_univ_three _
    rw [← he] at hh
    change 0 ≤ stationarityCost p ell (X + t • H)
    rw [stationarityCost_eq]
    linarith [hh]
  have hmin : IsLocalMin F 0 := Filter.Eventually.of_forall fun t => by
    rw [hzero]
    exact hnonneg t
  exact hmin.hasDerivAt_eq_zero (hasDerivAt_stationarityCost hp ell X H hx hb hw)

private theorem normSlope_zero (p : ℝ) (v : ι → ℝ) : normSlope p v 0 = 0 := by
  simp [normSlope, powerPair]

/-- Equality in the all-triples cost gives the actual directional stationarity equation. -/
theorem cost_stationarity_directional {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : ι → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (X : Fin 3 → ι → ℝ)
    (heq : pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X))
    (hx : ∀ j, 0 < lpNorm p (X j)) (hb : ∀ j, 0 < lpNorm p (stationarityPair X j))
    (hw : 0 < lpNorm p (stationarityTotal X)) (i : Fin 3) (h : ι → ℝ) :
    (2 - ell) * normSlope p (X i) h + ell * normSlope p (stationarityTotal X) h =
      normSlope p (stationarityPair X (projectionNext i)) h +
        normSlope p (stationarityPair X (projectionPrev i)) h := by
  fin_cases i
  · have hh := stationaritySlope_eq_zero hp hcost X ![h, 0, 0] heq hx hb hw
    simp only [stationaritySlope, stationarityTotal, stationarityPair, Fin.sum_univ_three] at hh
    simp [normSlope_zero, projectionNext, projectionPrev, stationarityTotal,
      stationarityPair, Fin.sum_univ_three] at hh ⊢
    linarith
  · have hh := stationaritySlope_eq_zero hp hcost X ![0, h, 0] heq hx hb hw
    simp only [stationaritySlope, stationarityTotal, stationarityPair, Fin.sum_univ_three] at hh
    simp [normSlope_zero, projectionNext, projectionPrev, stationarityTotal,
      stationarityPair, Fin.sum_univ_three] at hh ⊢
    linarith
  · have hh := stationaritySlope_eq_zero hp hcost X ![0, 0, h] heq hx hb hw
    simp only [stationaritySlope, stationarityTotal, stationarityPair, Fin.sum_univ_three] at hh
    simp [normSlope_zero, projectionNext, projectionPrev, stationarityTotal,
      stationarityPair, Fin.sum_univ_three] at hh ⊢
    linarith

/-- The coordinate equation uses the normalized total, with no extra factor of the exponent. -/
theorem cost_stationarity_coordinates {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : ι → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (X : Fin 3 → ι → ℝ)
    (heq : pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X))
    (hx : ∀ j, 0 < lpNorm p (X j)) (hb : ∀ j, 0 < lpNorm p (stationarityPair X j))
    (hw : 0 < lpNorm p (stationarityTotal X)) (i : Fin 3) (m : ι) :
    (2 - ell) * powerGradient p (X i m / lpNorm p (X i)) =
      powerGradient p (stationarityPair X (projectionNext i) m /
        lpNorm p (stationarityPair X (projectionNext i))) +
      powerGradient p (stationarityPair X (projectionPrev i) m /
        lpNorm p (stationarityPair X (projectionPrev i))) -
      ell * powerGradient p (stationarityTotal X m / lpNorm p (stationarityTotal X)) := by
  classical
  have hh := cost_stationarity_directional hp hcost X heq hx hb hw i (Pi.single m 1)
  rw [normSlope_eq_unitGradient hp _ _ (hx i), normSlope_eq_unitGradient hp _ _ hw,
    normSlope_eq_unitGradient hp _ _ (hb (projectionNext i)),
    normSlope_eq_unitGradient hp _ _ (hb (projectionPrev i))] at hh
  simp [Pi.single_apply] at hh
  linarith

end HlawkaSchatten.AboveExponent.Geometry
