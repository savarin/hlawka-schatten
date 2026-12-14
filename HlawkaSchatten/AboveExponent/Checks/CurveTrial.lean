/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Data.Fin.VecNotation
public import Lean.Elab.Tactic.Omega

/-!
# Exact fences for the original sixteen curve trials

The rational data describe the fixed knots and midpoint trials. Every
root fence is exact, and the exponent wrapper retains its numerator guard.
The full row and cover soundness remain separate from this primitive module.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten
open HlawkaSchatten.BelowExponent.Vertex
open Checks Checks.RationalInterval Checks.RationalPower

def curveKnotS : Fin 5 → ℚ := ![41/24,19/10,11/5,13/5,13/4]
def curveKnotL : Fin 5 → ℚ := ![626/625,9457/10000,8627/10000,383/500,321/500]
def curveKnotZ : Fin 5 → ℚ := ![1,91/100,83/100,77/100,18/25]
def curveNext (j : Fin 4) : Fin 5 := ⟨j.val + 1, by omega⟩
def curveLeft (j r : Fin 4) : ℚ :=
  curveKnotS j.castSucc + (curveKnotS (curveNext j) - curveKnotS j.castSucc) * r.val / 4
def curveRight (j r : Fin 4) : ℚ :=
  curveLeft j r + (curveKnotS (curveNext j) - curveKnotS j.castSucc) / 4
def curveTrial (j r : Fin 4) : ℚ :=
  curveKnotZ j.castSucc + (curveKnotZ (curveNext j) - curveKnotZ j.castSucc) * (2 * r.val + 1) / 8
def curveValueRat (j : Fin 4) (s : ℚ) : ℚ :=
  curveKnotL j.castSucc + (curveKnotL (curveNext j) - curveKnotL j.castSucc) *
    (1 / s - 1 / curveKnotS j.castSucc) /
    (1 / curveKnotS (curveNext j) - 1 / curveKnotS j.castSucc)
structure CurveTrialFences where
  zPowLeft : ℚ
  xLeft : ℚ
  root3Left : ℚ
  zPowRight : ℚ
  xRight : ℚ
  root3Right : ℚ
  innerLower : ℚ
  zLower : ℚ

def positiveRatPowerFence (I : RatBounds) (q L U : ℚ) : Bool :=
  decide (0 < q) && rootFence I q.num.toNat q.den L U

def curveCoefficients (j r : Fin 4) (d : CurveTrialFences) : Fin 3 → ℚ :=
  let a := curveLeft j r
  let b := curveRight j r
  let z := curveTrial j r
  let A := a * (2 - curveValueRat j a)
  let B := a * curveValueRat j a
  let C := b * (2 - curveValueRat j b)
  let D := b * curveValueRat j b
  let Y := (2 - z) * d.root3Left / 3
  let V := (2 - z) * d.root3Right / 3
  ![2*a*d.zLower - A*d.xLeft - B*Y,
    (a+b)*d.zLower - (A*d.xRight+C*d.xLeft+B*V+D*Y)/2,
    2*b*d.zLower - C*d.xRight - D*V]

def curveRowCheck (j r : Fin 4) (d : CurveTrialFences) : Bool :=
  let a := curveLeft j r
  let b := curveRight j r
  let z := curveTrial j r
  let p0 := a + 1
  let p1 := b + 1
  decide (0<a ∧ a<b ∧ 1/2≤z ∧ z≤1 ∧
    0<curveValueRat j a ∧ curveValueRat j a<2 ∧
    0<curveValueRat j b ∧ curveValueRat j b<2) &&
  positiveRatPowerFence (RatBounds.point z) p0 0 d.zPowLeft &&
  positiveRatPowerFence ⟨2,2+d.zPowLeft⟩ (1/p0) 0 d.xLeft &&
  positiveRatPowerFence (RatBounds.point 3) (1/p0) 0 d.root3Left &&
  positiveRatPowerFence (RatBounds.point z) p1 0 d.zPowRight &&
  positiveRatPowerFence ⟨2,2+d.zPowRight⟩ (1/p1) 0 d.xRight &&
  positiveRatPowerFence (RatBounds.point 3) (1/p1) 0 d.root3Right &&
  positiveRatPowerFence (RatBounds.point ((1-z)/2)) p1 d.innerLower 1 &&
  positiveRatPowerFence ⟨1+2*d.innerLower,3⟩ (1/p1) d.zLower 5 &&
  decide (∀ i : Fin 3, 0 < curveCoefficients j r d i)

/-- Positive rational exponents are bound to their exact numerator and denominator. -/
theorem positiveRatPowerFence_sound {I : RatBounds} {q L U : ℚ}
    (h : positiveRatPowerFence I q L U = true) {x : ℝ} (hx : Contains I x) :
    Contains (⟨L,U⟩ : RatBounds) (x ^ (q : ℝ)) := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hq, hf⟩
  have hqpos : 0 < q := of_decide_eq_true hq
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hqpos.le
  have hcast : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have he : (q.num.toNat : ℝ) / (q.den : ℝ) = (q : ℝ) := by
    rw [Rat.cast_def, hcast]
  simpa only [he] using rootFence_sound hf hx

end HlawkaSchatten.AboveExponent
