/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.MainActualArguments
public import HlawkaSchatten.AboveExponent.Checks.MainLowFunctionalConvex
public import HlawkaSchatten.AboveExponent.Calculus.LowActualExponent

/-!
# Original LOW interpolation on the actual quartet

All scalar domains and both knot values are supplied from the same
actual angular arguments. The finite binding and row checks stay explicit
here and are discharged by the literal cell consumers.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow

/-- The entire original CLOSED reciprocal-exponent interpolation consumes the SAME actual quartet. -/
theorem SharpTriple.low_actual_interpolated_support {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (R : Fin 2 → Checks.Support.Row)
    (hbind : ∀ k, P.check k.val (R k) = true) (hcheck : ∀ k, (R k).check = true)
    (b : Fin 2) :
    P.functional (1 / (p - 1)) b (Y.lowActualArguments P b) <
      (2 - lowTrialLine (1 / (p - 1))) * (∑ j : Fin 3, (P.point j : ℝ)) +
        lowTrialLine (1 / (p - 1)) + (∑ j : Fin 4, (P.e j : ℝ)) + (P.u : ℝ) := by
  have hP : P.Admissible := (LowParameters.check_sound (hbind 0)).1
  have hd0 := Y.main_d_argument_domains hp hp3 0 (hw 0) hD0
  have hd1 := Y.main_d_argument_domains hp hp3 1 (hw 1) hD1
  have ht := Y.main_t_argument_domains hp (hw 2) hT hhead (P.endpoint_real_mem b)
  have hD0nonneg (j : Fin 4) : 0 ≤ Y.lowActualArguments P b 0 j.val := by
    have he : Y.lowActualArguments P b 0 j.val = Y.mainDAngularArguments 0 j := by
      fin_cases j <;> rfl
    rw [he]
    exact (hd0 j).1
  have hD1nonneg (j : Fin 4) : 0 ≤ Y.lowActualArguments P b 1 j.val := by
    have he : Y.lowActualArguments P b 1 j.val = Y.mainDAngularArguments 1 j := by
      fin_cases j <;> rfl
    rw [he]
    exact (hd1 j).1
  have hTnonneg (j : Fin 3) : 0 ≤ Y.lowActualArguments P b 2 j.val := by
    have he : Y.lowActualArguments P b 2 j.val =
        Y.mainTAngularArguments (P.endpoints b : ℝ) j := by
      fin_cases j <;> rfl
    rw [he]
    exact (P.endpoint_real_mem b).1.trans (ht j).1
  have hk (k : Fin 2) := Y.low_actual_knot_support hp hp3 hw hD0 hD1 hT hhead
    (hbind k) (hcheck k) b
  exact P.functional_two_knot_strict hP b (Y.lowActualArguments P b)
    (actual_low_t_mem hp hp3) hD0nonneg hD1nonneg hTnonneg hk

end HlawkaSchatten.AboveExponent
