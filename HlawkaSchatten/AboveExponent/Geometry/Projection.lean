/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cyclic error projections and their quadratic payment

All parameters are real and fixed. The algebra does not assume a norm,
an exponent, stationarity or localization. Positive quadratic weights and
the exact comparison guards are hypotheses of the generic estimates.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Geometry

/-- The successor in the fixed order `(0,1,2)`. -/
def projectionNext (i : Fin 3) : Fin 3 := ![1, 2, 0] i

/-- The predecessor in the fixed order `(0,1,2)`. -/
def projectionPrev (i : Fin 3) : Fin 3 := ![2, 0, 1] i

/-- The reference row has one diagonal entry and two equal other entries. -/
noncomputable def projectionStar (u d : ℝ) (i m : Fin 3) : ℝ := if m = i then -d else u

/-- The diagonal projection vanishes on the reference row when `d = τ*u`. -/
noncomputable def projectionDiag (τ : ℝ) (e : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  e i + τ * (e (projectionNext i) + e (projectionPrev i)) / 2

/-- The two other entries are taken in the fixed cyclic order. -/
noncomputable def projectionSkew (e : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (e (projectionNext i) - e (projectionPrev i)) / 2

noncomputable def projectionInputError (x : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ)
    (u d : ℝ) (i m : Fin 3) : ℝ := x i m - n i * projectionStar u d i m

noncomputable def projectionTotal (x : Fin 3 → Fin 3 → ℝ) (m : Fin 3) : ℝ := ∑ i, x i m

noncomputable def projectionTotalError (x : Fin 3 → Fin 3 → ℝ) (a : ℝ) (m : Fin 3) : ℝ :=
  projectionTotal x m - a

noncomputable def projectionPairError (x : Fin 3 → Fin 3 → ℝ) (r : ℝ) (i m : Fin 3) : ℝ :=
  projectionTotal x m - x i m - r * (projectionTotal x i - x i i)

/-- The two projections permit an independent shift along each reference row. -/
theorem projection_shift {u d τ : ℝ} (hd : d = τ * u)
    (e : Fin 3 → ℝ) (i : Fin 3) (f : ℝ) :
    projectionDiag τ (fun m => e m - f * projectionStar u d i m) i = projectionDiag τ e i ∧
      projectionSkew (fun m => e m - f * projectionStar u d i m) i = projectionSkew e i := by
  subst d
  fin_cases i <;> constructor <;>
    simp [projectionDiag, projectionSkew, projectionStar, projectionNext, projectionPrev] <;> ring

/-- The pair sum and difference retain the fixed cyclic skew signs. -/
theorem projection_pair_identities (x : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ)
    {u d τ r : ℝ} (hd : d = τ * u) (hτ : τ + 2 * r = 1) (a : ℝ) (i : Fin 3) :
    let E := projectionInputError x n u d
    let W := projectionTotalError x a
    let Z := projectionPairError x r
    let Δ := fun k => projectionDiag τ (E k) k
    let R := fun k => projectionSkew (E k) k
    Z i (projectionNext i) + Z i (projectionPrev i) =
        Δ (projectionNext i) + (1 + 2 * r) * R (projectionNext i) +
          Δ (projectionPrev i) - (1 + 2 * r) * R (projectionPrev i) ∧
      Z i (projectionNext i) - Z i (projectionPrev i) =
        W (projectionNext i) - W (projectionPrev i) - 2 * R i := by
  subst d
  have ht : τ = 1 - 2 * r := by linarith
  fin_cases i <;> constructor <;>
    simp [projectionInputError, projectionTotalError, projectionPairError, projectionTotal,
      projectionDiag, projectionSkew, projectionStar, projectionNext, projectionPrev,
      Fin.sum_univ_three, ht] <;> ring

private theorem weighted_two_square {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (c d x y : ℝ) :
    (c * x + d * y) ^ 2 ≤ (c ^ 2 / A + d ^ 2 / B) * (A * x ^ 2 + B * y ^ 2) := by
  have heq (q z w : ℝ) (hw : w ≠ 0) : (q * z) ^ 2 = (q ^ 2 / w) * (w * z ^ 2) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hw]
    ring
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := (![c * x, d * y] : Fin 2 → ℝ))
    (f := (![c ^ 2 / A, d ^ 2 / B] : Fin 2 → ℝ))
    (g := (![A * x ^ 2, B * y ^ 2] : Fin 2 → ℝ))
    (by
      intro i _
      fin_cases i
      · change 0 ≤ c ^ 2 / A
        exact div_nonneg (sq_nonneg c) hA.le
      · change 0 ≤ d ^ 2 / B
        exact div_nonneg (sq_nonneg d) hB.le)
    (by
      intro i _
      fin_cases i
      · change 0 ≤ A * x ^ 2
        exact mul_nonneg hA.le (sq_nonneg x)
      · change 0 ≤ B * y ^ 2
        exact mul_nonneg hB.le (sq_nonneg y))
    (by
      intro i _
      fin_cases i
      · simpa using (heq c x A hA.ne').le
      · simpa using (heq d y B hB.ne').le)
  simpa [Fin.sum_univ_two] using hh

/-- A single fixed quadratic pays the diagonal and skew projections. -/
theorem projection_row_cauchy {cd co D M τ h : ℝ}
    (hcd : 0 < cd) (hco : 0 < co) (hD : 0 < D)
    (hbound : 1 / cd + τ ^ 2 / (2 * co) ≤ D) (hM : h ^ 2 / D + M ≤ 2 * co)
    (e : Fin 3 → ℝ) (i : Fin 3) :
    (projectionDiag τ e i ^ 2 + h ^ 2 * projectionSkew e i ^ 2) / D +
        M * projectionSkew e i ^ 2 ≤
      cd * e i ^ 2 + co * (e (projectionNext i) ^ 2 + e (projectionPrev i) ^ 2) := by
  let s := (e (projectionNext i) + e (projectionPrev i)) / 2
  let R := projectionSkew e i
  let Q := cd * e i ^ 2 + (2 * co) * s ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hcs := weighted_two_square (A := cd) (B := 2 * co) hcd
    (mul_pos (by norm_num : (0 : ℝ) < 2) hco) 1 τ (e i) s
  have hdiagEq : projectionDiag τ e i = e i + τ * s := by
    dsimp [projectionDiag, s]
    ring
  have hsq : projectionDiag τ e i ^ 2 ≤ D * Q := by
    have hh : projectionDiag τ e i ^ 2 ≤ (1 / cd + τ ^ 2 / (2 * co)) * Q := by
      rw [hdiagEq]
      simpa only [one_mul, one_pow] using hcs
    exact hh.trans (mul_le_mul_of_nonneg_right hbound hQ)
  have hdiag : projectionDiag τ e i ^ 2 / D ≤ Q := by
    apply (div_le_iff₀ hD).2
    simpa only [mul_comm] using hsq
  calc
    (projectionDiag τ e i ^ 2 + h ^ 2 * projectionSkew e i ^ 2) / D +
        M * projectionSkew e i ^ 2 =
        projectionDiag τ e i ^ 2 / D + (h ^ 2 / D + M) * R ^ 2 := by dsimp [R]; ring
    _ ≤ Q + (2 * co) * R ^ 2 :=
      add_le_add hdiag (mul_le_mul_of_nonneg_right hM (sq_nonneg R))
    _ = cd * e i ^ 2 + co * (e (projectionNext i) ^ 2 + e (projectionPrev i) ^ 2) := by
      dsimp [Q, s, R, projectionSkew]
      ring

/-- Any common shift supplies the three-point difference bound. -/
theorem projection_total_difference_le (W : Fin 3 → ℝ) (γ : ℝ) :
    (∑ i, (W (projectionNext i) - W (projectionPrev i)) ^ 2) ≤
      3 * ∑ i, (W i - γ) ^ 2 := by
  simp only [Fin.sum_univ_three, projectionNext, projectionPrev]
  norm_num
  nlinarith [sq_nonneg ((W 0 - γ) + (W 1 - γ) + (W 2 - γ))]

/-- One common coefficient pays both the sum and difference errors. -/
noncomputable def projectionCoefficient (D M cw : ℝ) : ℝ :=
  min (1 / (2 * D)) (1 / ((3 / 2) / cw + 2 / M))

/-- All six off-diagonal squares are paid, under the exact sum/difference identities. -/
theorem projection_energy_bound (Δ R W : Fin 3 → ℝ) (Z : Fin 3 → Fin 3 → ℝ)
    (h γ : ℝ) {D M cw : ℝ} (hD : 0 < D) (hM : 0 < M) (hcw : 0 < cw)
    (hsum : ∀ i, Z i (projectionNext i) + Z i (projectionPrev i) =
      Δ (projectionNext i) + h * R (projectionNext i) +
        Δ (projectionPrev i) - h * R (projectionPrev i))
    (hdiff : ∀ i, Z i (projectionNext i) - Z i (projectionPrev i) =
      W (projectionNext i) - W (projectionPrev i) - 2 * R i) :
    projectionCoefficient D M cw *
        (∑ i, (Z i (projectionNext i) ^ 2 + Z i (projectionPrev i) ^ 2)) ≤
      (∑ i, (Δ i ^ 2 + h ^ 2 * R i ^ 2)) / D +
        M * (∑ i, R i ^ 2) + cw * ∑ i, (W i - γ) ^ 2 := by
  let A := ∑ i, (Δ i ^ 2 + h ^ 2 * R i ^ 2)
  let T := ∑ i, R i ^ 2
  let S := ∑ i, (W i - γ) ^ 2
  let B := cw * S + M * T
  let C := (3 / 2 : ℝ) / cw + 2 / M
  let plus := ∑ i, (Z i (projectionNext i) + Z i (projectionPrev i)) ^ 2 / 2
  let minus := ∑ i, (Z i (projectionNext i) - Z i (projectionPrev i)) ^ 2 / 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => by positivity
  have hB : 0 ≤ B := by
    have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact add_nonneg (mul_nonneg hcw.le hS) (mul_nonneg hM.le hT)
  have hC : 0 < C := add_pos (div_pos (by norm_num) hcw) (div_pos (by norm_num) hM)
  have hz0 : 0 ≤ projectionCoefficient D M cw := by
    exact le_min (one_div_nonneg.mpr (by positivity)) (one_div_nonneg.mpr hC.le)
  have hplus : plus ≤ 2 * A := by
    calc
      plus ≤ ∑ i, ((Δ (projectionNext i) + h * R (projectionNext i)) ^ 2 +
          (Δ (projectionPrev i) - h * R (projectionPrev i)) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hsum i]
        nlinarith [sq_nonneg ((Δ (projectionNext i) + h * R (projectionNext i)) -
          (Δ (projectionPrev i) - h * R (projectionPrev i)))]
      _ = 2 * A := by
        simp [A, Fin.sum_univ_three, projectionNext, projectionPrev]
        ring
  have hfactor : (1 : ℝ) ^ 2 / (cw / 3) + (-2 : ℝ) ^ 2 / M = 2 * C := by
    dsimp [C]
    field_simp
  have hpoint (i : Fin 3) :
      (Z i (projectionNext i) - Z i (projectionPrev i)) ^ 2 / 2 ≤
        C * ((cw / 3) * (W (projectionNext i) - W (projectionPrev i)) ^ 2 + M * R i ^ 2) := by
    have hh := weighted_two_square (A := cw / 3) (B := M)
      (div_pos hcw (by norm_num : (0 : ℝ) < 3)) hM 1 (-2)
      (W (projectionNext i) - W (projectionPrev i)) (R i)
    rw [hfactor] at hh
    rw [hdiff i]
    nlinarith [hh]
  have hraw : minus ≤ C * ((cw / 3) *
      (∑ i, (W (projectionNext i) - W (projectionPrev i)) ^ 2) + M * T) := by
    calc
      minus ≤ ∑ i, C * ((cw / 3) *
          (W (projectionNext i) - W (projectionPrev i)) ^ 2 + M * R i ^ 2) :=
        Finset.sum_le_sum fun i _ => hpoint i
      _ = C * ((cw / 3) *
          (∑ i, (W (projectionNext i) - W (projectionPrev i)) ^ 2) + M * T) := by
        simp only [T, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.mul_sum]
  have hW : (cw / 3) * (∑ i, (W (projectionNext i) - W (projectionPrev i)) ^ 2) ≤ cw * S := by
    have hh := mul_le_mul_of_nonneg_left (projection_total_difference_le W γ)
      (div_nonneg hcw.le (by norm_num : (0 : ℝ) ≤ 3))
    dsimp [S]
    nlinarith [hh]
  have hminus : minus ≤ C * B := by
    exact hraw.trans (mul_le_mul_of_nonneg_left (add_le_add hW (le_refl (M * T))) hC.le)
  have hp : projectionCoefficient D M cw * plus ≤ A / D := by
    calc
      projectionCoefficient D M cw * plus ≤ projectionCoefficient D M cw * (2 * A) :=
        mul_le_mul_of_nonneg_left hplus hz0
      _ ≤ (1 / (2 * D)) * (2 * A) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = A / D := by field_simp
  have hm : projectionCoefficient D M cw * minus ≤ B := by
    calc
      projectionCoefficient D M cw * minus ≤ projectionCoefficient D M cw * (C * B) :=
        mul_le_mul_of_nonneg_left hminus hz0
      _ ≤ (1 / C) * (C * B) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hC.le hB)
      _ = B := by rw [← mul_assoc, one_div, inv_mul_cancel₀ hC.ne', one_mul]
  have hoff : (∑ i, (Z i (projectionNext i) ^ 2 + Z i (projectionPrev i) ^ 2)) =
      plus + minus := by
    dsimp [plus, minus]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hoff, mul_add]
  have hh := add_le_add hp hm
  dsimp [A, B, S, T] at hh
  linarith

end HlawkaSchatten.AboveExponent.Geometry
