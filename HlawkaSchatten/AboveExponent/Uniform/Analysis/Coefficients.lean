/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

/-! Ordinary rational coefficient arithmetic and its real evaluation/derivative interpretation. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform

noncomputable def analysisValue : List ℚ → ℝ → ℝ
  | [], _ => 0
  | q :: qs, x => (q : ℝ) + x*analysisValue qs x

def addCoefficients : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: addCoefficients xs ys

def scaleCoefficients (a : ℚ) : List ℚ → List ℚ
  | [] => []
  | q :: qs => (a*q) :: scaleCoefficients a qs

def subtractCoefficients (xs ys : List ℚ) : List ℚ :=
  addCoefficients xs (scaleCoefficients (-1) ys)

def multiplyCoefficients : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | q :: qs, ys => addCoefficients (scaleCoefficients q ys) (0 :: multiplyCoefficients qs ys)

def derivativeCoefficients : List ℚ → List ℚ
  | [] => []
  | [_] => []
  | _ :: q :: qs => addCoefficients (q :: qs) (0 :: derivativeCoefficients (q :: qs))

theorem analysisValue_add (xs ys : List ℚ) (x : ℝ) :
    analysisValue (addCoefficients xs ys) x = analysisValue xs x + analysisValue ys x := by
  induction xs generalizing ys with
  | nil => simp [addCoefficients, analysisValue]
  | cons q qs ih =>
      cases ys with
      | nil => simp [addCoefficients, analysisValue]
      | cons r rs =>
          simp only [addCoefficients, analysisValue, ih, Rat.cast_add]
          ring

theorem analysisValue_scale (a : ℚ) (xs : List ℚ) (x : ℝ) :
    analysisValue (scaleCoefficients a xs) x = (a : ℝ)*analysisValue xs x := by
  induction xs with
  | nil => simp [scaleCoefficients, analysisValue]
  | cons q qs ih =>
      simp only [scaleCoefficients, analysisValue, ih, Rat.cast_mul]
      ring

theorem analysisValue_subtract (xs ys : List ℚ) (x : ℝ) :
    analysisValue (subtractCoefficients xs ys) x = analysisValue xs x - analysisValue ys x := by
  simp [subtractCoefficients, analysisValue_add, analysisValue_scale, sub_eq_add_neg]

theorem analysisValue_multiply (xs ys : List ℚ) (x : ℝ) :
    analysisValue (multiplyCoefficients xs ys) x = analysisValue xs x * analysisValue ys x := by
  induction xs with
  | nil => simp [multiplyCoefficients, analysisValue]
  | cons q qs ih =>
      simp only [multiplyCoefficients, analysisValue_add, analysisValue_scale,
        analysisValue, ih, Rat.cast_zero]
      ring

theorem analysisValue_hasDerivAt (xs : List ℚ) (x : ℝ) :
    HasDerivAt (analysisValue xs) (analysisValue (derivativeCoefficients xs) x) x := by
  induction xs with
  | nil => simpa only [analysisValue, derivativeCoefficients] using hasDerivAt_const x (0 : ℝ)
  | cons q qs ih =>
      cases qs with
      | nil =>
          convert! hasDerivAt_const x (q : ℝ) using 1 <;>
            simp [analysisValue]
      | cons r rs =>
          have h := (hasDerivAt_const x (q : ℝ)).add ((hasDerivAt_id x).mul ih)
          convert! h using 1 <;>
            simp only [derivativeCoefficients, analysisValue_add, analysisValue,
              Rat.cast_zero, zero_add, one_mul, id_eq] <;> ring


end HlawkaSchatten.AboveExponent.Uniform
