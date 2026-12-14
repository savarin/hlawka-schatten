/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherNodesReal

/-!
# Coverage metadata for the original support nodes

Only the original two point lists, six rows and 114 entries are used.
The kernel checks lookup and incident-width metadata, not the power tests again.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal

def parameterAt (row : Fin 6) : Parameters := parameters[row.val]'(by exact row.isLt)

def supportPoints (side : Bool) : List ℚ :=
  if side then [0, 1/10, 3/10, 1/2, 13/20, 4/5, 1]
  else [0, 3/10, 1/2, 31/50, 69/100, 37/50, 39/50, 41/50, 43/50, 91/100, 24/25, 1]

def supportCells (side : Bool) : List (ℚ × ℚ) := (supportPoints side).zip (supportPoints side).tail

def supportSideI (row : Fin 6) (side : Bool) : ℚ := if side then (parameterAt row).v else 0

def nodePresent (row : Fin 6) (side : Bool) (x width : ℚ) : Bool :=
  entries.any fun entry => decide (entry.row = row.val ∧ entry.i = supportSideI row side ∧
    entry.x = x ∧ width ≤ entry.width)

abbrev parameterDomain (P : Parameters) : Prop :=
  1 < P.U ∧ 0 < P.h ∧ 0 < P.v ∧ P.v < P.k ∧ P.k ≤ P.L ∧ P.L < 1 ∧
    P.k < P.h * P.U ∧ (P.L + P.h * P.U - P.k) ^ 2 < 4 * (P.h * P.U - P.k)

def supportMetadataCheck : Bool :=
  (List.finRange 6).all fun row =>
    decide (parameterDomain (parameterAt row)) &&
      [false, true].all fun side => (supportCells side).all fun ab =>
        (decide (0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1) &&
          nodePresent row side ab.1 (ab.2 - ab.1)) && nodePresent row side ab.2 (ab.2 - ab.1)

-- Every original row/cell has both checked nodes with at least the needed incident width.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_support_metadata : supportMetadataCheck = true := by decide +kernel

private theorem adjacent_bracket (tail : List ℚ) (a b : ℚ) (x : ℝ)
    (hlast : (a :: tail).getLast? = some b) (ha : (a : ℝ) ≤ x) (hb : x ≤ (b : ℝ)) (hab : a ≠ b) :
    ∃ lo hi : ℚ, (lo, hi) ∈ (a :: tail).zip tail ∧ (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) := by
  induction tail generalizing a with
  | nil =>
    have he : a = b := by simpa only [List.getLast?_singleton, Option.some.injEq] using hlast
    exact (hab he).elim
  | cons c tail ih =>
    by_cases hxc : x ≤ (c : ℝ)
    · refine ⟨a, c, ?_, ha, hxc⟩
      exact List.mem_cons_self
    · have hcx : (c : ℝ) < x := lt_of_not_ge hxc
      have hcb : c ≠ b := by intro he; subst c; exact (not_lt_of_ge hb) hcx
      have hlast' : (c :: tail).getLast? = some b := by simpa using hlast
      rcases ih c hlast' hcx.le hcb with ⟨lo, hi, hm, hlo, hhi⟩
      refine ⟨lo, hi, ?_, hlo, hhi⟩
      exact List.mem_cons_of_mem _ hm

/-- The unchanged original point lists cover every real point of the whole closed unit interval. -/
theorem support_cells_cover (side : Bool) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ab ∈ supportCells side, (ab.1 : ℝ) ≤ x ∧ x ≤ (ab.2 : ℝ) := by
  cases side
  · simpa only [Prod.exists, supportCells, supportPoints, Bool.false_eq_true, ↓reduceIte, List.tail_cons] using
      adjacent_bracket [3/10, 1/2, 31/50, 69/100, 37/50, 39/50, 41/50, 43/50, 91/100, 24/25, 1]
        0 1 x rfl (by simpa only [Rat.cast_zero] using hx.1)
        (by simpa only [Rat.cast_one] using hx.2) (by norm_num)
  · simpa only [Prod.exists, supportCells, supportPoints, ↓reduceIte, List.tail_cons] using
      adjacent_bracket [1/10, 3/10, 1/2, 13/20, 4/5, 1] 0 1 x rfl (by simpa only [Rat.cast_zero] using hx.1)
        (by simpa only [Rat.cast_one] using hx.2) (by norm_num)

end HlawkaSchatten.AboveExponent.Checks.HighFinal
