/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.IntegralTaylor
public import HlawkaSchatten.DiagonalConstruction.NormHessian
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral power remainders and unit-vector defects

The integral definition includes equal endpoints and affine paths through zero.
The unit-vector identity uses the gradient at the second vector.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Calculus

open MeasureTheory
open HlawkaSchatten.DiagonalConstruction

/-- The divided power remainder, defined by an integral even on the diagonal. -/
noncomputable def powerRemainder (p x y : ℝ) : ℝ :=
  (p - 1) * ∫ t in (0 : ℝ)..1, (1 - t) * |y + t * (x - y)| ^ (p - 2)

/-- Exact second-order power identity for every signed chord. -/
theorem abs_rpow_eq_linear_add_powerRemainder {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    |x| ^ p = |y| ^ p + p * (|y| ^ (p - 2) * y) * (x - y) +
      p * powerRemainder p x y * (x - y) ^ 2 := by
  have h := abs_rpow_integral_identity hp y (x - y)
  have hxy : y + (x - y) = x := by ring
  rw [hxy] at h
  calc
    |x| ^ p = |y| ^ p + p * |y| ^ (p - 2) * y * (x - y) +
        p * (p - 1) * (x - y) ^ 2 *
          ∫ t in (0 : ℝ)..1, (1 - t) * |y + t * (x - y)| ^ (p - 2) := h
    _ = _ := by unfold powerRemainder; ring

/-- The diagonal value is an ordinary constant-integrand identity for every real exponent. -/
theorem powerRemainder_self (p y : ℝ) :
    powerRemainder p y y = (p - 1) / 2 * |y| ^ (p - 2) := by
  have hlin : (∫ t in (0 : ℝ)..1, (1 - t)) = (1 : ℝ) / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun t : ℝ => t)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
    norm_num
  simp only [powerRemainder, sub_self, mul_zero, add_zero]
  rw [intervalIntegral.integral_mul_const (|y| ^ (p - 2)) (fun t : ℝ => 1 - t), hlin]
  ring

/-- Fixed-exponent joint continuity includes zero and equal coordinates. -/
theorem continuous_powerRemainder {p : ℝ} (hp : 2 < p) :
    Continuous (fun z : ℝ × ℝ => powerRemainder p z.1 z.2) := by
  have ha : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      z.1.2 + z.2 * (z.1.1 - z.1.2)) :=
    continuous_fst.snd.add
      (continuous_snd.mul (continuous_fst.fst.sub continuous_fst.snd))
  have hF : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      (1 - z.2) * |z.1.2 + z.2 * (z.1.1 - z.1.2)| ^ (p - 2)) :=
    (continuous_const.sub continuous_snd).mul
      (ha.abs.rpow_const fun _ => Or.inr (by linarith))
  have hI : Continuous (fun z : ℝ × ℝ =>
      ∫ t in (0 : ℝ)..1, (1 - t) * |z.2 + t * (z.1 - z.2)| ^ (p - 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF 0 1
  change Continuous (fun z : ℝ × ℝ => (p - 1) *
    ∫ t in (0 : ℝ)..1, (1 - t) * |z.2 + t * (z.1 - z.2)| ^ (p - 2))
  exact continuous_const.mul hI

/-- Nonnegativity uses no integrability premise, including at exponents below two. -/
theorem powerRemainder_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ℝ) :
    0 ≤ powerRemainder p x y := by
  unfold powerRemainder
  apply mul_nonneg (sub_nonneg.mpr hp)
  apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  intro t ht
  exact mul_nonneg (sub_nonneg.mpr ht.2) (Real.rpow_nonneg (abs_nonneg _) _)

/-- On unit power sums, the sum of remainders is the defect of the gradient at `Y`. -/
theorem sum_powerRemainder_eq_unitDefect {ι : Type*} [Fintype ι]
    {p : ℝ} (hp : 2 < p) (X Y : ι → ℝ)
    (hX : powerSum p X = 1) (hY : powerSum p Y = 1) :
    (∑ i, powerRemainder p (X i) (Y i) * (X i - Y i) ^ 2) =
      1 - powerPair p Y X := by
  have hself : powerPair p Y Y = powerSum p Y := by
    simpa only [powerPair, powerQuad, pow_two, mul_assoc] using powerQuad_self hp Y
  have hsum : powerSum p X = powerSum p Y +
      p * (powerPair p Y X - powerPair p Y Y) +
      p * (∑ i, powerRemainder p (X i) (Y i) * (X i - Y i) ^ 2) := by
    calc
      powerSum p X = ∑ i, (|Y i| ^ p +
          p * (|Y i| ^ (p - 2) * Y i) * (X i - Y i) +
          p * powerRemainder p (X i) (Y i) * (X i - Y i) ^ 2) := by
        exact Finset.sum_congr rfl fun i _ =>
          abs_rpow_eq_linear_add_powerRemainder hp (X i) (Y i)
      _ = _ := by
        simp only [powerSum, powerPair, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [hself, hX, hY] at hsum
  have hp0 : p ≠ 0 := by linarith
  apply mul_left_cancel₀ hp0
  nlinarith only [hsum]

end HlawkaSchatten.AboveExponent.Calculus
