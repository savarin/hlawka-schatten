/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.Continuity
public import HlawkaSchatten.AboveExponent.Uniform.Trial.FromRoot
public import Mathlib.Topology.Order.IntermediateValue

/-! Choose one interior root of the supplied bracket, then construct both jet identities on it. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

/-- Every actual row caller must prove these signs for its literal authored lower/upper functions. -/
theorem nonempty_bracketedTrial_of_signs {p lower upper : ℝ}
    (hp : 27 / 10 ≤ p) (hOrder : max 0 lower < upper) (hCap : upper < 33 / 250)
    (hLeft : scalarTrialPhi p (max 0 lower) < 0) (hRight : 0 < scalarTrialPhi p upper) :
    Nonempty (BracketedTrial p lower upper) := by
  have hp1 : 1 < p := by linarith
  have hcont0 := continuousOn_scalarTrialPhi hp1 (show upper ≤ 3 / 20 by linarith only [hCap])
  have hcont : ContinuousOn (scalarTrialPhi p) (Icc (max 0 lower) upper) :=
    hcont0.mono (fun _r hr => ⟨(le_max_left 0 lower).trans hr.1, hr.2⟩)
  obtain ⟨r, hr, hPhi⟩ := intermediate_value_Icc hOrder.le hcont ⟨hLeft.le, hRight.le⟩
  have hLower : max 0 lower < r := by
    apply lt_of_le_of_ne hr.1
    intro he
    have he' : r = max 0 lower := he.symm
    rw [he'] at hPhi
    linarith only [hPhi, hLeft]
  have hUpper : r < upper := by
    apply lt_of_le_of_ne hr.2
    intro he
    rw [he] at hPhi
    linarith only [hPhi, hRight]
  exact ⟨bracketedTrialOfRoot hp hLower hUpper hCap hPhi⟩

/-- When the authored lower bound is nonpositive, use the actual classical endpoint sign at zero. -/
theorem nonempty_bracketedTrial_of_zero_or_lower {p lower upper : ℝ}
    (hp : 27 / 10 ≤ p) (hOrder : max 0 lower < upper) (hCap : upper < 33 / 250)
    (hZero : scalarTrialPhi p 0 < 0)
    (hLower : 0 < lower → scalarTrialPhi p lower < 0)
    (hUpper : 0 < scalarTrialPhi p upper) : Nonempty (BracketedTrial p lower upper) := by
  apply nonempty_bracketedTrial_of_signs hp hOrder hCap _ hUpper
  by_cases hl : lower ≤ 0
  · simpa only [max_eq_left hl] using hZero
  · simpa only [max_eq_right (lt_of_not_ge hl).le] using hLower (lt_of_not_ge hl)

end HlawkaSchatten.AboveExponent.Uniform
