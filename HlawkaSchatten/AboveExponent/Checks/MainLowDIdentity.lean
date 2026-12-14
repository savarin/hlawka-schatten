/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowFunctional
public import HlawkaSchatten.AboveExponent.Checks.MainLowActualPowers
public import HlawkaSchatten.AboveExponent.Geometry.MainActualArguments
public import HlawkaSchatten.AboveExponent.Geometry.LowAngularParameterPayment

/-!
# Original LOW D functional and actual angular excess

This is an identity on the SAME actual D coordinates. No angular
estimate or finite check is added as a hypothesis in the conversion.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow

noncomputable def mainDPrimal (P : LowParameters) (p : ℝ) (i : Fin 3) (x : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 4, ((P.C j i : ℝ) * x j + (P.e j : ℝ) * min 1 (x j ^ p))

/-- The original D functional is its full primal contribution minus exactly its primed budget excess. -/
theorem Checks.MainLow.LowParameters.dFunctional_actual_identity (P : LowParameters)
    {s : ℝ} (hs : 0 < s) (i : Fin 3) (d : ℝ) (x : Fin 4 → ℝ) (hx : ∀ j, 0 ≤ x j) :
    P.dFunctional (1 / s) i d (fourNatArguments (fun j => x j ^ s)) =
      mainDPrimal P (s + 1) i x - (d / s) *
        (lowTrialLine (1 / s) * x 0 ^ s + (2 - lowTrialLine (1 / s)) *
          (x 1 ^ s + x 2 ^ s + x 3 ^ s) - 2) := by
  have harg (j : Fin 4) : fourNatArguments (fun k => x k ^ s) j.val = x j ^ s := by
    fin_cases j <;> rfl
  have h0 := P.scalar_actual_value hs (hx 0) i d 0
  have h1 := P.scalar_actual_value hs (hx 1) i d 1
  have h2 := P.scalar_actual_value hs (hx 2) i d 2
  have h3 := P.scalar_actual_value hs (hx 3) i d 3
  simp only [LowParameters.dFunctional, mainDPrimal, harg, Fin.sum_univ_four]
  rw [h0, h1, h2, h3]
  norm_num
  ring

/-- All four original actual D ratios have nonnegative signs, including any vanishing coordinate. -/
theorem SharpTriple.main_d_primal_nonneg {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) (hw : 0 < stationarityTotal Y.inputs i)
    (hD : Y.IsDColumn i i) :
    ∀ j, 0 ≤ (![Y.columnTotalRatio i i, Y.columnAbsRatio i i 0,
      Y.columnAbsRatio i i 1, Y.columnAbsRatio i i 2] : Fin 4 → ℝ) j := by
  have hd := Y.column_head_domains hp i i false hw hD (by simp)
  intro j
  fin_cases j
  · exact hd.2.1
  · exact (hd.2.2.1 0).1
  · exact (hd.2.2.1 1).1
  · exact (hd.2.2.1 2).1

/-- The SAME actual D score subtracts the original explicitly named primed excess. -/
theorem SharpTriple.low_d_functional_actual_identity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (P : LowParameters) (i : Fin 3) (d : ℝ)
    (hw : 0 < stationarityTotal Y.inputs i) (hD : Y.IsDColumn i i) :
    P.dFunctional (1 / (p - 1)) i d (fourNatArguments (Y.mainDAngularArguments i)) =
      mainDPrimal P p i ![Y.columnTotalRatio i i, Y.columnAbsRatio i i 0,
        Y.columnAbsRatio i i 1, Y.columnAbsRatio i i 2] -
      (d / (p - 1)) * Y.primedDExcess (lowTrialLine (1 / (p - 1))) i := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have h := P.dFunctional_actual_identity hs i d
    ![Y.columnTotalRatio i i, Y.columnAbsRatio i i 0,
      Y.columnAbsRatio i i 1, Y.columnAbsRatio i i 2] (Y.main_d_primal_nonneg hp i hw hD)
  have he : (fun j : Fin 4 =>
      (![Y.columnTotalRatio i i, Y.columnAbsRatio i i 0,
        Y.columnAbsRatio i i 1, Y.columnAbsRatio i i 2] : Fin 4 → ℝ) j ^ (p - 1)) =
      Y.mainDAngularArguments i := by
    funext j
    fin_cases j <;> rfl
  rw [he] at h
  simpa [SharpTriple.primedDExcess, Fin.sum_univ_three] using h

end HlawkaSchatten.AboveExponent
