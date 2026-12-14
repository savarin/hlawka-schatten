/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.List.GetD

/-! # Original checked guard occurrences also control their exact lower endpoints -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex RationalInterval

/-- The exact lower endpoint used in a checked guard has the same prescribed sign. -/
theorem checked_guard_lower {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (hcheck : graphCheck I nodes guards = true) (g : NamedGuard) (hg : g ∈ guards) :
    guardHolds g.label ((((nodes.map Node.bounds).getD g.node ⟨0,0⟩).lo : ℚ) : ℝ) := by
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcheck).2 g hg
  cases hlookup : (nodes.map Node.bounds)[g.node]? with
  | none => simp only [checkGuard, hlookup, Bool.false_eq_true] at hc
  | some b =>
      have hp := Bool.and_eq_true_iff.mp
        (show (validCheck b && decide (if guardStrict g.label then 0 < b.lo else 0 ≤ b.lo)) = true by
          simpa only [checkGuard, hlookup] using hc)
      rw [List.getD_eq_getElem?_getD, hlookup, Option.getD_some]
      by_cases hs : guardStrict g.label = true
      · have hrat : (0 : ℚ) < b.lo := of_decide_eq_true (by simpa only [hs, if_true] using hp.2)
        have hreal : (0 : ℝ) < (b.lo : ℝ) := Rat.cast_pos.mpr hrat
        simpa only [guardHolds, hs, if_true] using hreal
      · have hs' : guardStrict g.label = false := Bool.eq_false_iff.mpr hs
        have hrat : (0 : ℚ) ≤ b.lo := of_decide_eq_true (by simpa only [hs', Bool.false_eq_true, if_false] using hp.2)
        have hreal : (0 : ℝ) ≤ (b.lo : ℝ) := Rat.cast_nonneg.mpr hrat
        simpa only [guardHolds, hs', Bool.false_eq_true, if_false] using hreal

end HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
