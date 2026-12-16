/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.ChebyshevCoefficients

/-! Data-free witness contracts. Every finite field must be paid in each concrete certificate. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open scoped BigOperators

def rationalValue : List ℚ → ℚ → ℚ
  | [], _ => 0
  | q :: qs, x => q + x * rationalValue qs x

def thirteenLogSeries (q : ℚ) : ℚ :=
  2 * ∑ k ∈ Finset.range 13, q ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℚ)

def thirteenLogRemainder (q : ℚ) : ℚ := 2 * q ^ 27 / (27 * (1 - q ^ 2))

structure LogAnchorData where
  argument : ℚ
  inverted : Bool
  twos : ℕ
  lower : ℚ
  upper : ℚ

namespace LogAnchorData

def reduced (d : LogAnchorData) : ℚ :=
  (if d.inverted then 1 / d.argument else d.argument) / (2 : ℚ) ^ d.twos

def ratio (d : LogAnchorData) : ℚ := (d.reduced - 1) / (d.reduced + 1)

def rawBounds (d : LogAnchorData) : ℚ × ℚ :=
  let lo := (d.twos : ℚ) * thirteenLogSeries (1 / 3) + thirteenLogSeries d.ratio
  let hi := (d.twos : ℚ) *
      (thirteenLogSeries (1 / 3) + thirteenLogRemainder (1 / 3)) +
    thirteenLogSeries d.ratio + thirteenLogRemainder d.ratio
  if d.inverted then (-hi, -lo) else (lo, hi)

structure Checks (d : LogAnchorData) : Prop where
  argument_pos : 0 < d.argument
  reduced_lower : 1 ≤ d.reduced
  reduced_upper : d.reduced ≤ 2
  lower_paid : d.lower ≤ d.rawBounds.1
  upper_paid : d.rawBounds.2 ≤ d.upper

end LogAnchorData

structure LogApproxData where
  coefficients : List ℚ
  rawLogCoefficients : List ℚ
  anchor : LogAnchorData
  lower : ℚ
  center : ℚ
  error : ℚ
  residualChebyshev : List ℚ
  residualBound : ℚ

namespace LogApproxData

def centeredLogCoefficients (d : LogApproxData) : List ℚ :=
  addCoefficients d.rawLogCoefficients
    [d.center - rationalValue d.rawLogCoefficients (1 / 2)]

structure Checks (d : LogApproxData) : Prop where
  anchor : d.anchor.Checks
  midpoint : rationalValue d.coefficients (1 / 2) = d.anchor.argument
  lower_pos : 0 < d.lower
  error_nonneg : 0 ≤ d.error
  residual_nonneg : 0 ≤ d.residualBound
  residual_identity :
    subtractCoefficients (derivativeCoefficients d.coefficients)
      (multiplyCoefficients d.coefficients (derivativeCoefficients d.rawLogCoefficients)) =
        chebyshevSumCoefficientsFrom 0 d.residualChebyshev
  residual_norm : rationalCoefficientNorm d.residualChebyshev ≤ d.residualBound
  center_lower : d.anchor.lower - (1 : ℚ) / (10 ^ 14) ≤ d.center
  center_upper : d.center ≤ d.anchor.upper + (1 : ℚ) / (10 ^ 14)
  error_paid : d.residualBound / (2 * d.lower) + d.anchor.upper - d.anchor.lower +
    (1 : ℚ) / (10 ^ 14) ≤ d.error

end LogApproxData

structure PowerApproxData where
  base : LogApproxData
  approximation : LogApproxData
  numerator : List ℚ
  denominator : List ℚ
  numeratorChebyshev : List ℚ
  denominatorChebyshev : List ℚ
  signedResidualChebyshev : List ℚ
  denominatorLower : ℚ
  numeratorMagnitude : ℚ
  denominatorMagnitude : ℚ
  signedResidualBound : ℚ
  error : ℚ
  upperMultiplier : ℚ

namespace PowerApproxData

structure Checks (d : PowerApproxData) : Prop where
  base : d.base.Checks
  approximation : d.approximation.Checks
  denominator_pos : 0 < d.denominatorLower
  numerator_identity : d.numerator = chebyshevSumCoefficientsFrom 0 d.numeratorChebyshev
  denominator_identity : d.denominator = chebyshevSumCoefficientsFrom 0 d.denominatorChebyshev
  numerator_norm : rationalCoefficientNorm d.numeratorChebyshev ≤ d.numeratorMagnitude
  denominator_norm : rationalCoefficientNorm d.denominatorChebyshev ≤ d.denominatorMagnitude
  residual_nonneg : 0 ≤ d.signedResidualBound
  residual_identity :
    subtractCoefficients
      (multiplyCoefficients d.numerator d.base.centeredLogCoefficients)
      (multiplyCoefficients d.denominator d.approximation.centeredLogCoefficients) =
        chebyshevSumCoefficientsFrom 0 d.signedResidualChebyshev
  residual_norm : rationalCoefficientNorm d.signedResidualChebyshev ≤ d.signedResidualBound
  error_nonneg : 0 ≤ d.error
  error_upper : d.error < 1 / 20000
  error_paid : (d.signedResidualBound + d.base.error * d.numeratorMagnitude +
    d.approximation.error * d.denominatorMagnitude) / d.denominatorLower ≤ d.error
  upper_paid : 1 / (1 - d.error) ≤ d.upperMultiplier

end PowerApproxData

/-- The concrete polynomial certificate supplies this analytic premise at every actual case root. -/
def PolynomialLowerBound (coefficients : List ℚ) (lower : ℚ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, (lower : ℝ) ≤ analysisValue coefficients x

end HlawkaSchatten.AboveExponent.Uniform
