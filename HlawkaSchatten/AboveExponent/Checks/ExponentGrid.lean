/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Data.Real.Archimedean
public import Mathlib.Tactic

/-! # Closed uniform exponent cells include both terminal endpoints -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks

theorem closed_uniform_grid_cover {a b : ℕ} (hab : a < b) {x : ℝ}
    (hx0 : (a : ℝ) ≤ x) (hx1 : x ≤ (b : ℝ)) :
    ∃ j ∈ Finset.Ico a b, (j : ℝ) ≤ x ∧ x ≤ ((j+1 : ℕ) : ℝ) := by
  rcases lt_or_eq_of_le hx1 with hxb | hxeq
  · let j := ⌊x⌋₊
    have hxnonneg : 0 ≤ x := (Nat.cast_nonneg a).trans hx0
    have hjx : (j : ℝ) ≤ x := Nat.floor_le hxnonneg
    have haj : a ≤ j := Nat.le_floor hx0
    have hjb : j < b := by exact_mod_cast (hjx.trans_lt hxb)
    refine ⟨j,Finset.mem_Ico.mpr ⟨haj,hjb⟩,hjx,?_⟩
    simpa only [j,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one x).le
  · have hb1 : 1 ≤ b := by omega
    refine ⟨b-1,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_,?_⟩
    · rw [hxeq]
      exact_mod_cast (Nat.sub_le b 1)
    · rw [hxeq,Nat.sub_add_cancel hb1]

theorem closed_scaled_grid_cover {a b d : ℕ} (hab : a < b) (hd : 0 < d) {p : ℝ}
    (hp0 : (a : ℝ)/d ≤ p) (hp1 : p ≤ (b : ℝ)/d) :
    ∃ j ∈ Finset.Ico a b, (j : ℝ)/d ≤ p ∧ p ≤ ((j+1 : ℕ) : ℝ)/d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : (a : ℝ) ≤ (d : ℝ)*p := by
    simpa only [mul_comm] using (div_le_iff₀ hdR).mp hp0
  have h1 : (d : ℝ)*p ≤ (b : ℝ) := by
    simpa only [mul_comm] using (le_div_iff₀ hdR).mp hp1
  obtain ⟨j,hj,hl,hu⟩ := closed_uniform_grid_cover hab h0 h1
  refine ⟨j,hj,(div_le_iff₀ hdR).mpr ?_,(le_div_iff₀ hdR).mpr ?_⟩
  · simpa only [mul_comm] using hl
  · simpa only [mul_comm] using hu

end HlawkaSchatten.AboveExponent.Checks
