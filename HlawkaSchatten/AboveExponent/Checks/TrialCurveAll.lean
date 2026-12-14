/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow00
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow01
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow02
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow03
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow10
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow11
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow12
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow13
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow20
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow21
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow22
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow23
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow30
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow31
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow32
public import HlawkaSchatten.AboveExponent.Checks.TrialCurveRow33
public import Mathlib.Tactic.FinCases

/-! # Exact aggregation of all sixteen original curve rows -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

/-- Every typed original row is checked, with no finite premise or omitted index. -/
theorem curveTrialTable_checks : ∀ j r, curveRowCheck j r (curveTrialTable j r) = true := by
  intro j r
  fin_cases j <;> fin_cases r
  · exact curveTrialTable_row00
  · exact curveTrialTable_row01
  · exact curveTrialTable_row02
  · exact curveTrialTable_row03
  · exact curveTrialTable_row10
  · exact curveTrialTable_row11
  · exact curveTrialTable_row12
  · exact curveTrialTable_row13
  · exact curveTrialTable_row20
  · exact curveTrialTable_row21
  · exact curveTrialTable_row22
  · exact curveTrialTable_row23
  · exact curveTrialTable_row30
  · exact curveTrialTable_row31
  · exact curveTrialTable_row32
  · exact curveTrialTable_row33

end HlawkaSchatten.AboveExponent
