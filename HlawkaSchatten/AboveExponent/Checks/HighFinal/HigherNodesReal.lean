/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherNodeSoundness

/-!
# All 114 original support nodes have their real meaning

The original checked list is reused. The six fixed parameter domains
are computed by the kernel, not added as an uncomputed acceptance guard.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal

private def parameterGuards (P : Parameters) : Bool :=
  decide (1 < P.U ∧ 0 < P.h * P.U ∧ 0 ≤ P.k ∧ P.v ≤ P.k ∧ P.k ≤ 1)

private theorem all_parameter_guards : parameters.all parameterGuards = true := by decide +kernel

/-- Every one of the original 114 entries has its actual parameter and real support inequality. -/
theorem all_higher_nodes_real (entry : Entry) (he : entry ∈ entries) :
    ∃ P : Parameters, parameters[entry.row]? = some P ∧
      HlawkaSchatten.AboveExponent.positiveColumnSupport (P.U : ℝ) (entry.x : ℝ)
        (((P.k - entry.i) * (1 - entry.x) : ℚ) : ℝ) ≤ (higherNodeRight P entry : ℝ) := by
  have hcheck : checkEntry entry = true := (List.all_eq_true.mp all_higher_nodes) entry he
  cases hget : parameters[entry.row]? with
  | none => simp only [checkEntry, hget, Bool.false_eq_true] at hcheck
  | some P =>
    have hmem : P ∈ parameters := List.mem_of_getElem? hget
    have hg : parameterGuards P = true := (List.all_eq_true.mp all_parameter_guards) P hmem
    have hP : 1 < P.U ∧ 0 < P.h * P.U ∧ 0 ≤ P.k ∧ P.v ≤ P.k ∧ P.k ≤ 1 :=
      of_decide_eq_true hg
    exact ⟨P, rfl, higher_node_entry_sound entry P hget hP hcheck⟩

end HlawkaSchatten.AboveExponent.Checks.HighFinal
