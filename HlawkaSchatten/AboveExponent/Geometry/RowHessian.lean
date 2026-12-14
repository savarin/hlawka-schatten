/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.AllRow
public import HlawkaSchatten.AboveExponent.Calculus.SignedPower
public import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The Hessian at zeros of the actual scalar row form

The whole-vector norms remain fixed as the scalar row varies. The
quadratic form below is the second derivative divided by `p * (p - 1)`.
Scalar entries may vanish; no direction is divided out.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Geometry

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology

/-- The first directional coefficient divided by the exponent. -/
noncomputable def rowSlope {n : ℕ} (p ell : ℝ) (X : Fin 3 → Fin n → ℝ)
    (r h : Fin 3 → ℝ) : ℝ :=
  (2 - ell) * (∑ i, powerGradient p (r i) * h i / lpNorm p (X i) ^ (p - 1)) +
    ell * (powerGradient p (scalarTotal r) * scalarTotal h /
      lpNorm p (stationarityTotal X) ^ (p - 1)) -
      ∑ i, powerGradient p (scalarPair r i) * scalarPair h i /
        lpNorm p (stationarityPair X i) ^ (p - 1)

/-- The actual directional Hessian divided by the positive factor `p * (p - 1)`. -/
noncomputable def rowHessianForm {n : ℕ} (p ell : ℝ) (X : Fin 3 → Fin n → ℝ)
    (r h : Fin 3 → ℝ) : ℝ :=
  (2 - ell) * (∑ i, |r i| ^ (p - 2) * (h i) ^ 2 / lpNorm p (X i) ^ (p - 1)) +
    ell * (|scalarTotal r| ^ (p - 2) * (scalarTotal h) ^ 2 /
      lpNorm p (stationarityTotal X) ^ (p - 1)) -
      ∑ i, |scalarPair r i| ^ (p - 2) * (scalarPair h i) ^ 2 /
        lpNorm p (stationarityPair X i) ^ (p - 1)

private theorem scalarTotal_line (r h : Fin 3 → ℝ) (s : ℝ) :
    scalarTotal (r + s • h) = scalarTotal r + s * scalarTotal h := by
  simp only [scalarTotal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

private theorem scalarPair_line (r h : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    scalarPair (r + s • h) i = scalarPair r i + s * scalarPair h i := by
  simp only [scalarPair, scalarTotal_line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem hasDerivAt_abs_power_line {p : ℝ} (hp : 2 < p)
    (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => |a + s * b| ^ p)
      (p * powerGradient p (a + t * b) * b) t := by
  have hd := (hasDerivAt_abs_rpow (a + t * b) (by linarith : 1 < p)).comp t
    (((hasDerivAt_id t).mul_const b).const_add a)
  simp only [powerGradient, id_eq, one_mul] at hd ⊢
  convert! hd using 1; ring

private theorem hasDerivAt_gradient_power_line {p : ℝ} (hp : 2 < p)
    (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => powerGradient p (a + s * b) * b)
      ((p - 1) * |a + t * b| ^ (p - 2) * b ^ 2) t := by
  have hd := ((hasDerivAt_signedPowerSlope hp (a + t * b)).comp t
    (((hasDerivAt_id t).mul_const b).const_add a)).mul_const b
  simp only [powerGradient, id_eq, one_mul] at hd ⊢
  convert! hd using 1; ring

/-- The actual row form has its first derivative through every scalar zero. -/
theorem hasDerivAt_rowForm_line {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (X : Fin 3 → Fin n → ℝ)
    (_hx : ∀ i, 0 < lpNorm p (X i))
    (_hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (_hw : 0 < lpNorm p (stationarityTotal X)) (r h : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rowForm p ell X (r + s • h))
      (p * rowSlope p ell X (r + t • h) h) t := by
  have hi (i : Fin 3) := (hasDerivAt_abs_power_line hp (r i) (h i) t).div_const
    (lpNorm p (X i) ^ (p - 1))
  have ht := (hasDerivAt_abs_power_line hp (scalarTotal r) (scalarTotal h) t).div_const
    (lpNorm p (stationarityTotal X) ^ (p - 1))
  have hj (i : Fin 3) :=
    (hasDerivAt_abs_power_line hp (scalarPair r i) (scalarPair h i) t).div_const
      (lpNorm p (stationarityPair X i) ^ (p - 1))
  have hd := (((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)).const_mul
    (2 - ell)).add (ht.const_mul ell)).sub
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hj i))
  simp only [rowForm, rowSlope, scalarTotal_line, scalarPair_line, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hd ⊢
  convert! hd using 1; ring

private theorem hasDerivAt_rowSlope_line {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (X : Fin 3 → Fin n → ℝ) (r h : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rowSlope p ell X (r + s • h) h)
      ((p - 1) * rowHessianForm p ell X (r + t • h) h) t := by
  have hi (i : Fin 3) := (hasDerivAt_gradient_power_line hp (r i) (h i) t).div_const
    (lpNorm p (X i) ^ (p - 1))
  have ht := (hasDerivAt_gradient_power_line hp (scalarTotal r) (scalarTotal h) t).div_const
    (lpNorm p (stationarityTotal X) ^ (p - 1))
  have hj (i : Fin 3) :=
    (hasDerivAt_gradient_power_line hp (scalarPair r i) (scalarPair h i) t).div_const
      (lpNorm p (stationarityPair X i) ^ (p - 1))
  have hd := (((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)).const_mul
    (2 - ell)).add (ht.const_mul ell)).sub
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hj i))
  simp only [rowSlope, rowHessianForm, scalarTotal_line, scalarPair_line, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hd ⊢
  convert! hd using 1; ring

/-- The derivative of the actual derivative exists at every real line parameter. -/
theorem hasDerivAt_deriv_rowForm_line {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (X : Fin 3 → Fin n → ℝ)
    (hx : ∀ i, 0 < lpNorm p (X i))
    (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X)) (r h : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ => rowForm p ell X (r + s • h)))
      (p * (p - 1) * rowHessianForm p ell X (r + t • h) h) t := by
  have he : deriv (fun s : ℝ => rowForm p ell X (r + s • h)) =
      fun s => p * rowSlope p ell X (r + s • h) h :=
    funext fun s => (hasDerivAt_rowForm_line hp X hx hb hw r h s).deriv
  rw [he]
  convert! (hasDerivAt_rowSlope_line hp X r h t).const_mul p using 1; ring

private theorem second_nonneg_of_localMin {f : ℝ → ℝ} {x d₁ d₂ : ℝ}
    (hmin : IsLocalMin f x) (h₁ : HasDerivAt f d₁ x)
    (h₂ : HasDerivAt (deriv f) d₂ x) : 0 ≤ d₂ := by
  by_contra hn
  have hnegative : deriv (deriv f) x < 0 := by
    rw [h₂.deriv]
    exact lt_of_not_ge hn
  have hzero : deriv f x = 0 := by
    rw [h₁.deriv]
    exact hmin.hasDerivAt_eq_zero h₁
  have hmax := isLocalMax_of_deriv_deriv_neg hnegative hzero h₁.continuousAt
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmin, hmax] with y hle hge
    exact le_antisymm hge hle
  have hsecond : deriv (deriv f) x = 0 := by
    have he := heq.deriv.deriv_eq
    simpa only [deriv_const', deriv_const] using he
  exact (ne_of_lt hnegative) hsecond

/-- A zero of the globally nonnegative row form has a positive-semidefinite Hessian. -/
theorem rowHessianForm_nonneg_of_zero {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (X : Fin 3 → Fin n → ℝ)
    (hx : ∀ i, 0 < lpNorm p (X i))
    (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X)) (r₀ : Fin 3 → ℝ)
    (hrow : ∀ r : Fin 3 → ℝ, 0 ≤ rowForm p ell X r)
    (hzero : rowForm p ell X r₀ = 0) (h : Fin 3 → ℝ) :
    0 ≤ rowHessianForm p ell X r₀ h := by
  have hmin : IsLocalMin (fun s : ℝ => rowForm p ell X (r₀ + s • h)) 0 := by
    apply Filter.Eventually.of_forall
    intro s
    simpa only [zero_smul, add_zero, hzero] using hrow (r₀ + s • h)
  have h₁ := hasDerivAt_rowForm_line (ell := ell) hp X hx hb hw r₀ h 0
  have h₂ := hasDerivAt_deriv_rowForm_line (ell := ell) hp X hx hb hw r₀ h 0
  have hnonneg := second_nonneg_of_localMin hmin h₁ h₂
  simp only [zero_smul, add_zero] at hnonneg
  exact (mul_nonneg_iff_of_pos_left (mul_pos (by linarith) (by linarith))).mp hnonneg

/-- Actual cost equality supplies the Hessian inequality at every actual base column. -/
theorem rowHessianForm_column_nonneg_of_cost_eq {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (lpNorm p) a b c + ell * lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (lpNorm p) (X 0) (X 1) (X 2) +
        ell * lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < lpNorm p (X i))
    (hb : ∀ i, 0 < lpNorm p (stationarityPair X i))
    (hw : 0 < lpNorm p (stationarityTotal X)) (m : Fin n) (h : Fin 3 → ℝ) :
    0 ≤ rowHessianForm p ell X (fun i => X i m) h := by
  exact rowHessianForm_nonneg_of_zero hp X hx hb hw (fun i => X i m)
    (rowForm_nonneg_of_cost_eq hp hcost X heq hx hb hw)
    (rowForm_column_eq_zero hp hcost X heq hx hb hw m) h

end HlawkaSchatten.AboveExponent.Geometry
