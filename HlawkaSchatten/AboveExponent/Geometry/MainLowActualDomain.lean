/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.LowOneTOrderedDomain
public import HlawkaSchatten.AboveExponent.Geometry.MainLowBoxes
public import HlawkaSchatten.AboveExponent.Geometry.MainActualArguments

/-!
# Actual original LOW guarded domain

The point is the SAME three actual own lengths. The .38 inequalities
are relative drift guards, not the later absolute floor.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

structure MainLowDomain (n : Fin 3 → ℝ) (rho : ℝ) : Prop where
  units : ∀ j, n j ∈ Set.Icc (0 : ℝ) 1
  projection : rho ∈ Set.Icc (0 : ℝ) 1
  ordered : n 1 ≤ n 0
  size : 1 ≤ ∑ j, n j
  short01 : (4 / 25 : ℝ) ≤ n 0 + n 1
  short12 : (4 / 25 : ℝ) ≤ n 1 + n 2
  drift : ∀ i, (-19 / 50 : ℝ) ≤ n i - (19 / 50 : ℝ) * ((∑ j, n j) - n i)

/-- Actual D/D/T data pay every shared original guarded-polytope premise. -/
theorem SharpTriple.main_low_actual_domain {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (horder : lpNorm p (Y.inputs 1) ≤ lpNorm p (Y.inputs 0)) :
    MainLowDomain (fun j => lpNorm p (Y.inputs j))
      (Y.columnAbsRatio 2 2 2 ^ (p - 1)) := by
  have hlabel (m : Fin 3) : Y.HasColumnLabel m m := by
    fin_cases m
    · exact Or.inl hD0
    · exact Or.inl hD1
    · exact Or.inr hT
  have hheads (m : Fin 3) (ht : Y.IsTColumn m m) :
      stationarityTotal Y.inputs m < Y.pairUnit m m := by
    fin_cases m
    · have hd := hD0.1
      have hh := ht.1 0
      change 0 < Y.inputs 0 0 at hh
      linarith only [hd, hh]
    · have hd := hD1.1
      have hh := ht.1 1
      change 0 < Y.inputs 1 1 at hh
      linarith only [hd, hh]
    · exact hhead
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hd := Y.column_head_domains hp 2 2 true (hw 2) hT (fun _ => hhead)
  refine ⟨(fun j => ⟨(Y.input_pos j).le, Y.input_le_one j⟩),
    ⟨Real.rpow_nonneg (hd.2.2.1 2).1 _,
      Real.rpow_le_one (hd.2.2.1 2).1 (hd.2.2.1 2).2 hs.le⟩, horder, ?_, ?_, ?_, ?_⟩
  · simpa [inputSizeSum, Fin.sum_univ_three] using Y.input_sum_gt_one.le
  · have h := Y.low_complementary_input_sum_gt hp hp3 hw hlabel hheads 2
    simpa [projectionNext, projectionPrev] using h.le
  · have h := Y.low_complementary_input_sum_gt hp hp3 hw hlabel hheads 0
    simpa [projectionNext, projectionPrev, add_comm] using h.le
  · intro i
    have h := Y.input_length_drift_38 hp (by linarith only [hp3]) i
    simp only [Fin.sum_univ_three, inputSizeSum] at h ⊢
    linarith only [h]

/-- The actual guarded domain belongs to an original closed box with its retained projection tag. -/
theorem MainLowDomain.exists_original_box {n : Fin 3 → ℝ} {rho : ℝ}
    (h : MainLowDomain n rho) :
    ∃ c : Fin 21, (mainLowBoxes c).Contains (n 0) (n 1) (n 2) rho :=
  main_low_boxes_cover (h.units 0) (h.units 1) (h.units 2) h.projection h.ordered

end HlawkaSchatten.AboveExponent
