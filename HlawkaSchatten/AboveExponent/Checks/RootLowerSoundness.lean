/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.GuardLowerSoundness

/-! # Original square-root fences pay the selected lower-root square inequality -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex RationalInterval

theorem checkFrom_node {I B : List RatBounds} {nodes : List Node} {j : ℕ} {node : Node}
    (hcheck : checkFrom I B nodes = true) (hget : nodes[j]? = some node) :
    nodeCheck I (B ++ (nodes.take j).map Node.bounds) node = true := by
  induction nodes generalizing B j with
  | nil => simp at hget
  | cons n ns ih =>
      obtain ⟨hn, hns⟩ := Bool.and_eq_true_iff.mp hcheck
      cases j with
      | zero =>
          have he : n = node := by simpa using hget
          subst node
          simpa using hn
      | succ j =>
          have hget' : ns[j]? = some node := by simpa using hget
          have hh := ih hns hget'
          simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using hh

/-- No extra discriminant test: nonnegativity and the lower square already occur in the checked fence. -/
theorem checked_root_lower_square {I : List RatBounds} {nodes : List Node}
    {guards : List NamedGuard} {j i : ℕ} {node : Node} {D : ℝ}
    (hcheck : graphCheck I nodes guards = true) (hget : nodes[j]? = some node)
    (hop : node.operation = .rootHalf i)
    (hdisc : Contains (((nodes.take j).map Node.bounds).getD i ⟨0,0⟩) D) :
    0 ≤ (node.bounds.lo : ℝ) ∧ (node.bounds.lo : ℝ) ^ 2 ≤ D := by
  have hc := checkFrom_node
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcheck).1).2 hget
  have hp := Bool.and_eq_true_iff.mp hc |>.2
  simp only [List.nil_append, hop] at hp
  cases hread : ((nodes.take j).map Node.bounds)[i]? with
  | none =>
      have hr : (List.take j (nodes.map Node.bounds))[i]? = none := by simpa only [List.map_take] using hread
      simp [primitiveBounds, hr] at hp
  | some b =>
      by_cases hf : RationalPower.rootFence b 1 2 node.bounds.lo node.bounds.hi = true
      · have hr := (RationalPower.rootFence_eq_true b 1 2 node.bounds.lo node.bounds.hi).mp hf
        have hL : (0 : ℚ) ≤ node.bounds.lo := hr.2.2.2.1
        have hsq : node.bounds.lo ^ 2 ≤ b.lo := by simpa only [pow_one] using hr.2.2.2.2.2.1
        have hLr : (0 : ℝ) ≤ (node.bounds.lo : ℝ) := Rat.cast_nonneg.mpr hL
        have hsqr : (node.bounds.lo : ℝ) ^ 2 ≤ (b.lo : ℝ) := by exact_mod_cast hsq
        rw [List.getD_eq_getElem?_getD, hread, Option.getD_some] at hdisc
        exact ⟨hLr, hsqr.trans hdisc.1⟩
      · have hf' : RationalPower.rootFence b 1 2 node.bounds.lo node.bounds.hi = false :=
          Bool.eq_false_iff.mpr hf
        have hr : (List.take j (nodes.map Node.bounds))[i]? = some b := by simpa only [List.map_take] using hread
        simp [primitiveBounds, hr, hf'] at hp

end HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
