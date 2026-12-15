module

public import HlawkaSchatten.AboveExponent.UpperRay.TotalVariance
public import HlawkaSchatten.AboveExponent.Calculus.PowerRemainder
public import Mathlib.Algebra.BigOperators.Fin

/-! Actual unit-vector use of Appendix Q's signed total-row assembly.
The two scalar curvature bounds remain the explicit analytic inputs. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Calculus

theorem unit_coordinate_le_constant {p a : ℝ} (X : Fin 3 → ℝ)
    (hp : 0 < p) (ha : 0 ≤ a)
    (hX : powerSum p X = 3 * a ^ p) :
    X 0 ≤ a ∨ X 1 ≤ a ∨ X 2 ≤ a := by
  by_contra! h
  have h0 := Real.rpow_lt_rpow ha h.1 hp
  have h1 := Real.rpow_lt_rpow ha h.2.1 hp
  have h2 := Real.rpow_lt_rpow ha h.2.2 hp
  have hx0 : 0 < X 0 := ha.trans_lt h.1
  have hx1 : 0 < X 1 := ha.trans_lt h.2.1
  have hx2 : 0 < X 2 := ha.trans_lt h.2.2
  simp only [powerSum, Fin.sum_univ_three, abs_of_pos hx0,
    abs_of_pos hx1, abs_of_pos hx2] at hX
  linarith

theorem signed_coefficient_square_le {w F L : ℝ}
    (hp : 0 ≤ w → (575 / 1000 : ℝ) * F ≤ L)
    (hn : w < 0 → (338 / 1000 : ℝ) * F ≤ L) :
    F * ((575 / 1000 : ℝ) * (max w 0) ^ 2 +
      (338 / 1000 : ℝ) * (max (-w) 0) ^ 2) ≤ L * w ^ 2 := by
  by_cases hw : 0 ≤ w
  · have h := mul_le_mul_of_nonneg_right (hp hw) (sq_nonneg w)
    simp only [max_eq_left hw, max_eq_right (neg_nonpos.mpr hw), zero_pow,
      mul_zero, add_zero]
    nlinarith only [h]
  · have hw' : w < 0 := lt_of_not_ge hw
    have h := mul_le_mul_of_nonneg_right (hn hw') (sq_nonneg w)
    simp only [max_eq_right hw'.le, max_eq_left (neg_nonneg.mpr hw'.le),
      zero_pow, mul_zero, zero_add, neg_sq]
    nlinarith only [h]

theorem total_unit_defect_variance {p a lam F : ℝ} (X : Fin 3 → ℝ)
    (hp : 2 < p) (ha : 0 ≤ a) (hF : 0 ≤ F)
    (hX : powerSum p X = 1) (haunit : 3 * a ^ p = 1)
    (hpos : ∀ i, 0 ≤ X i - a →
      (575 / 1000 : ℝ) * F ≤ lam * powerRemainder p (X i) a)
    (hneg : ∀ i, X i - a < 0 →
      (338 / 1000 : ℝ) * F ≤ lam * powerRemainder p (X i) a) :
    F * (39 / 100 : ℝ) *
      ((X 0 - a) ^ 2 + (X 1 - a) ^ 2 + (X 2 - a) ^ 2 -
        ((X 0 - a) + (X 1 - a) + (X 2 - a)) ^ 2 / 3) ≤
      lam * (1 - powerPair p (fun _ : Fin 3 => a) X) := by
  have hcoord := unit_coordinate_le_constant X (by linarith : 0 < p) ha
    (hX.trans haunit.symm)
  have hsign : X 0 - a ≤ 0 ∨ X 1 - a ≤ 0 ∨ X 2 - a ≤ 0 := by
    simpa only [sub_nonpos] using hcoord
  have hv := mul_le_mul_of_nonneg_left
    (total_signed_variance (X 0 - a) (X 1 - a) (X 2 - a) hsign) hF
  have h0 := signed_coefficient_square_le (hpos 0) (hneg 0)
  have h1 := signed_coefficient_square_le (hpos 1) (hneg 1)
  have h2 := signed_coefficient_square_le (hpos 2) (hneg 2)
  have hY : powerSum p (fun _ : Fin 3 => a) = 1 := by
    simp only [powerSum, Fin.sum_univ_three, abs_of_nonneg ha]
    linarith only [haunit]
  have hid := sum_powerRemainder_eq_unitDefect hp X (fun _ : Fin 3 => a) hX hY
  simp only [Fin.sum_univ_three] at hid
  have hmul := congrArg (fun t : ℝ => lam * t) hid
  nlinarith only [hv, h0, h1, h2, hmul]

end HlawkaSchatten.AboveExponent.UpperRay
