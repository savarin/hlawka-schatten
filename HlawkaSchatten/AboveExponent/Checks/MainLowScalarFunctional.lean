/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowRealData
public import HlawkaSchatten.AboveExponent.Checks.MainLowValue
public import HlawkaSchatten.AboveExponent.Calculus.OriginalKnotConvexity

/-!
# Original LOW scalar functional at both closed knots

The affine penalties use the original trial line. Numerical bounds are
not repeated, and zero angular coordinates remain in the convexity domain.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support

noncomputable def lowKnotT (knot : ℕ) : ℝ := if knot = 0 then 10 / 17 else 1 / 2

noncomputable def lowPenaltyAlpha (d : ℝ) (j : Fin 4) : ℝ :=
  (if j = 0 then 29747 / 20000 else 10253 / 20000) * d

noncomputable def lowPenaltyBeta (d : ℝ) (j : Fin 4) : ℝ :=
  (if j = 0 then -(57 / 200) else 57 / 200) * d

noncomputable def LowParameters.scalarFunctional (P : LowParameters)
    (t : ℝ) (i : Fin 3) (d : ℝ) (j : Fin 4) (y : ℝ) : ℝ :=
  (P.C j i : ℝ) * y ^ t - (lowPenaltyAlpha d j * t + lowPenaltyBeta d j) * y +
    (P.e j : ℝ) * min 1 (y ^ (1 + t))

/-- Both original scalar requests are exactly the SAME reciprocal-exponent functional. -/
theorem LowParameters.scalar_knot_value (P : LowParameters) (knot : ℕ)
    (i : Fin 3) (d lo hi : ℚ) (j : Fin 4) (y : ℝ) :
    (P.scalar knot j i (d / knotS knot) lo hi).value y =
      P.scalarFunctional (lowKnotT knot) i (d : ℝ) j y := by
  by_cases hk : knot = 0 <;> by_cases hj : j = 0
  all_goals
    norm_num [LowParameters.scalar, RequestSignature.value, cappedValue,
      LowParameters.scalarFunctional, lowKnotT, lowPenaltyAlpha, lowPenaltyBeta,
      knotK, knotR, knotS, knotL, hk, hj, Rat.cast_mul, Rat.cast_div]
    <;> ring <;> simp

/-- The entire actual scalar contribution is convex, including capped and zero cases. -/
theorem LowParameters.scalarFunctional_convex (P : LowParameters) (hP : P.Admissible)
    (i : Fin 3) (d : ℝ) (j : Fin 4) {y tau : ℝ} (hy : 0 ≤ y) (htau : 0 < tau) :
    ConvexOn ℝ (Set.Ici tau) (fun t : ℝ => P.scalarFunctional t i d j y) := by
  exact original_scalar_support_exponent_convex hy htau
    (P.real_coefficients_nonneg hP j i) ((P.bonus_real_nonneg hP).1 j)

/-- The reciprocal-exponent constant offsets retain both original rational multipliers. -/
theorem lowKnotT_original_constants (knot : ℕ) (d : ℚ) :
    (d / knotS knot : ℚ) = d * (if knot = 0 then 10 / 17 else 1 / 2) ∧
    ((2 * (d / knotS knot) : ℚ) : ℝ) = 2 * lowKnotT knot * (d : ℝ) := by
  by_cases hk : knot = 0 <;> norm_num [knotS, lowKnotT, hk, Rat.cast_mul, Rat.cast_div]
    <;> ring <;> simp

end HlawkaSchatten.AboveExponent.Checks.MainLow
