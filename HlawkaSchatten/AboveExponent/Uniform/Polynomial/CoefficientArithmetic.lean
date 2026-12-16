/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.Coefficients
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.Bernstein
/-! Ordinary computable rational coefficient arithmetic, with unconditional polynomial soundness. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.PolynomialCoefficientArithmetic
open scoped Polynomial BigOperators
open Polynomial PolynomialBernstein

theorem of_add (xs ys : List ℚ) :
    ofPowerCoeffs (addCoefficients xs ys) = ofPowerCoeffs xs + ofPowerCoeffs ys := by
  induction xs generalizing ys with
  | nil => simp [addCoefficients, ofPowerCoeffs]
  | cons q qs ih =>
      cases ys with
      | nil => simp [addCoefficients, ofPowerCoeffs]
      | cons r rs =>
          simp only [addCoefficients, ofPowerCoeffs, ih, map_add]
          ring

theorem of_scale (a : ℚ) (xs : List ℚ) :
    ofPowerCoeffs (scaleCoefficients a xs) = C a * ofPowerCoeffs xs := by
  induction xs with
  | nil => simp [scaleCoefficients, ofPowerCoeffs]
  | cons q qs ih =>
      simp only [scaleCoefficients, ofPowerCoeffs, ih, map_mul]
      ring

theorem of_subtract (xs ys : List ℚ) :
    ofPowerCoeffs (subtractCoefficients xs ys) = ofPowerCoeffs xs - ofPowerCoeffs ys := by
  simp [subtractCoefficients, of_add, of_scale, sub_eq_add_neg]

theorem of_multiply (xs ys : List ℚ) :
    ofPowerCoeffs (multiplyCoefficients xs ys) = ofPowerCoeffs xs * ofPowerCoeffs ys := by
  induction xs with
  | nil => simp [multiplyCoefficients, ofPowerCoeffs]
  | cons q qs ih =>
      simp only [multiplyCoefficients, of_add, of_scale, ofPowerCoeffs, ih, map_zero, zero_add]
      ring

def powerCoefficients (cs : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n+1 => multiplyCoefficients cs (powerCoefficients cs n)

theorem of_power (cs : List ℚ) (n : ℕ) :
    ofPowerCoeffs (powerCoefficients cs n) = (ofPowerCoeffs cs)^n := by
  induction n with
  | zero => simp [powerCoefficients, ofPowerCoeffs]
  | succ n ih =>
      simp only [powerCoefficients, of_multiply, ih, pow_succ]
      ring

def monomialCoefficients : ℕ → List ℚ
  | 0 => [1]
  | n+1 => 0 :: monomialCoefficients n

theorem of_monomial (n : ℕ) : ofPowerCoeffs (monomialCoefficients n) = X^n := by
  induction n with
  | zero => simp [monomialCoefficients, ofPowerCoeffs]
  | succ n ih =>
      simp only [monomialCoefficients, ofPowerCoeffs, map_zero, zero_add, ih, pow_succ]
      ring

def chebyCoefficientPair : ℕ → List ℚ × List ℚ
  | 0 => ([1], [-1, 2])
  | n+1 =>
      let ab := chebyCoefficientPair n
      (ab.2, subtractCoefficients (multiplyCoefficients [-2, 4] ab.2) ab.1)

noncomputable def polynomialChebyPair : ℕ → ℚ[X] × ℚ[X]
  | 0 => (1, 2*X-1)
  | n+1 =>
      let ab := polynomialChebyPair n
      (ab.2, (4*X-2)*ab.2-ab.1)

theorem of_cheby_pair (n : ℕ) :
    ofPowerCoeffs (chebyCoefficientPair n).1 = (polynomialChebyPair n).1 ∧
    ofPowerCoeffs (chebyCoefficientPair n).2 = (polynomialChebyPair n).2 := by
  induction n with
  | zero =>
      norm_num [chebyCoefficientPair, polynomialChebyPair, ofPowerCoeffs, C_ofNat] <;> ring
  | succ n ih =>
      constructor
      · exact ih.2
      · simp only [chebyCoefficientPair, polynomialChebyPair, of_subtract, of_multiply]
        rw [ih.2, ih.1]
        have h : ofPowerCoeffs [-2, 4] = 4*X-2 := by
          norm_num [ofPowerCoeffs, C_ofNat] <;> ring
        rw [h]

def chebyCoefficientsFrom : ℕ → List ℚ → List ℚ
  | _, [] => []
  | n, q :: qs =>
      addCoefficients (scaleCoefficients q (chebyCoefficientPair n).1)
        (chebyCoefficientsFrom (n+1) qs)

noncomputable def polynomialChebyFrom : ℕ → List ℚ → ℚ[X]
  | _, [] => 0
  | n, q :: qs => C q * (polynomialChebyPair n).1 + polynomialChebyFrom (n+1) qs

theorem of_cheby_from (n : ℕ) (cs : List ℚ) :
    ofPowerCoeffs (chebyCoefficientsFrom n cs) = polynomialChebyFrom n cs := by
  induction cs generalizing n with
  | nil => rfl
  | cons q qs ih =>
      simp only [chebyCoefficientsFrom, polynomialChebyFrom, of_add, of_scale,
        (of_cheby_pair n).1, ih]

/-- A total exact binomial evaluator, including out-of-range indices. -/
def chooseForCoefficients (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem chooseForCoefficients_eq (n k : ℕ) : chooseForCoefficients n k = n.choose k := by
  by_cases h : k ≤ n
  · simp only [chooseForCoefficients, if_pos h]
    exact (Nat.choose_eq_factorial_div_factorial h).symm
  · simp only [chooseForCoefficients, if_neg h]
    exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)).symm

def bernsteinCoefficientsFrom (n k : ℕ) : List ℚ → List ℚ
  | [] => []
  | b :: bs =>
      addCoefficients
        (scaleCoefficients (b * (chooseForCoefficients n k : ℚ))
          (multiplyCoefficients (monomialCoefficients k) (powerCoefficients [1, -1] (n-k))))
        (bernsteinCoefficientsFrom n (k+1) bs)

noncomputable def polynomialBernsteinFrom (n k : ℕ) : List ℚ → ℚ[X]
  | [] => 0
  | b :: bs => C b * _root_.bernsteinPolynomial ℚ n k + polynomialBernsteinFrom n (k+1) bs

theorem of_bernstein_from (n k : ℕ) (bs : List ℚ) :
    ofPowerCoeffs (bernsteinCoefficientsFrom n k bs) = polynomialBernsteinFrom n k bs := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
      simp only [bernsteinCoefficientsFrom, polynomialBernsteinFrom, of_add, of_scale,
        of_multiply, of_monomial, of_power, ih]
      norm_num [ofPowerCoeffs, _root_.bernsteinPolynomial, chooseForCoefficients_eq]
      ring

theorem polynomial_bernstein_from_ofFn (n k m : ℕ) (b : Fin m → ℚ) :
    polynomialBernsteinFrom n k (List.ofFn b) =
      ∑ i : Fin m, C (b i) * _root_.bernsteinPolynomial ℚ n (k+i.val) := by
  induction m generalizing k with
  | zero => simp [polynomialBernsteinFrom]
  | succ m ih =>
      simp only [List.ofFn_succ, polynomialBernsteinFrom, Fin.sum_univ_succ, ih,
        Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm]

theorem polynomial_bernstein_from_ofFn_self (n : ℕ) (b : Fin (n+1) → ℚ) :
    polynomialBernsteinFrom n 0 (List.ofFn b) = PolynomialBernstein.bernsteinPolynomial n b := by
  rw [polynomial_bernstein_from_ofFn]
  simp only [PolynomialBernstein.bernsteinPolynomial, Nat.zero_add]

end HlawkaSchatten.AboveExponent.Uniform.PolynomialCoefficientArithmetic
