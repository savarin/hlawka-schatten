/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairResponse
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Actual regularity on the positive large-pair chart

All smoothness and differentiability premises needed by the critical-point
calculus follow from the displayed functions and their nonzero denominators.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

private theorem contDiffAt_B (n : ℕ) {p T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    ContDiffAt ℝ n (largePairB p) T := by
  have ht : ContDiffAt ℝ n (fun t : ℝ => t ^ p) T :=
    contDiffAt_id.rpow_const_of_ne hT.ne'
  have hb : 1 - T ^ p ≠ 0 := (sub_pos.mpr (Real.rpow_lt_one hT.le hT1 hp)).ne'
  have hh : ContDiffAt ℝ n (fun t : ℝ => (1 - t ^ p) ^ (1 / p)) T :=
    ((contDiffAt_const (c := (1 : ℝ))).sub ht).rpow_const_of_ne hb
  convert! hh using 1

/-- Every finite regularity order holds for the actual forward response on 0<T<1. -/
theorem contDiffAt_largePairH (n : ℕ) {p r C T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    ContDiffAt ℝ n (largePairH p r C) T := by
  have hb := contDiffAt_B n hp hT hT1
  have hline : ContDiffAt ℝ n (fun t : ℝ => r ^ (p - 1) * t) T :=
    (contDiffAt_const (c := r ^ (p - 1))).mul contDiffAt_id
  have hnum := (contDiffAt_const (c := (1 : ℝ))).sub
    ((contDiffAt_const (c := C ^ (p - 1))).mul (hb.add hline))
  have hden : ContDiffAt ℝ n (fun t : ℝ => t ^ p) T :=
    contDiffAt_id.rpow_const_of_ne hT.ne'
  convert! hnum.div hden (Real.rpow_pos_of_pos hT p).ne' using 1

/-- Every finite regularity order holds for the actual reverse response on 0<T<1. -/
theorem contDiffAt_largePairR (n : ℕ) {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    ContDiffAt ℝ n (largePairR p r C κ) T := by
  have hb : ContDiffAt ℝ n (fun t : ℝ => largePairB p t ^ (p - 1)) T :=
    (contDiffAt_B n hp hT hT1).rpow_const_of_ne
    (largePairB_pos hp hT hT1).ne'
  have ht : ContDiffAt ℝ n (fun t : ℝ => t ^ (p - 1)) T :=
    contDiffAt_id.rpow_const_of_ne hT.ne'
  have hnum := ((contDiffAt_const (c := (1 : ℝ))).sub
    ((contDiffAt_const (c := C)).mul hb)).sub ((contDiffAt_const (c := κ * r * C)).mul ht)
  have hden : ContDiffAt ℝ n (fun t : ℝ => t ^ p) T :=
    contDiffAt_id.rpow_const_of_ne hT.ne'
  convert! hnum.div hden (Real.rpow_pos_of_pos hT p).ne' using 1

/-- The actual denominator is smooth wherever the chart is positive. -/
theorem contDiffAt_largePairD (n : ℕ) {p r κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    ContDiffAt ℝ n (largePairD p r κ) T := by
  have hv := ((contDiffAt_B n hp hT hT1).mul (contDiffAt_const (c := r))).div contDiffAt_id hT.ne'
  have hh := (contDiffAt_const (c := (1 : ℝ))).sub ((contDiffAt_const (c := κ)).mul hv)
  convert! hh using 1

/-- The actual forward logarithmic slope is differentiable; no derivative oracle is needed. -/
theorem differentiableAt_largePairN {p r C T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) (hH : largePairH p r C T ≠ 0) :
    DifferentiableAt ℝ (largePairN p r C) T := by
  have hh : ContDiffAt ℝ 1 (deriv (largePairH p r C)) T :=
    (contDiffAt_largePairH 2 hp hT hT1).derivWithin (by norm_num)
  have hnum := contDiffAt_id.mul hh
  have hquot := hnum.div (contDiffAt_largePairH 1 hp hT hT1) hH
  convert! hquot.differentiableAt_one using 1

/-- The actual reverse logarithmic slope is differentiable at every nonzero response. -/
theorem differentiableAt_largePairM {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) (hR : largePairR p r C κ T ≠ 0) :
    DifferentiableAt ℝ (largePairM p r C κ) T := by
  have hh : ContDiffAt ℝ 1 (deriv (largePairR p r C κ)) T :=
    (contDiffAt_largePairR 2 hp hT hT1).derivWithin (by norm_num)
  have hnum := contDiffAt_id.mul hh
  have hquot := hnum.div (contDiffAt_largePairR 1 hp hT hT1) hR
  convert! hquot.differentiableAt_one using 1

/-- The actual denominator logarithmic slope is differentiable at every nonzero denominator. -/
theorem differentiableAt_largePairL {p r κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) (hd : largePairD p r κ T ≠ 0) :
    DifferentiableAt ℝ (largePairL p r κ) T := by
  have hb : ContDiffAt ℝ 1 (fun t : ℝ => largePairB p t ^ (p - 1)) T :=
    (contDiffAt_B 1 hp hT hT1).rpow_const_of_ne
    (largePairB_pos hp hT hT1).ne'
  have hden := (contDiffAt_id.mul hb).mul (contDiffAt_largePairD 1 (r := r) (κ := κ) hp hT hT1)
  have hn : T * largePairB p T ^ (p - 1) * largePairD p r κ T ≠ 0 :=
    mul_ne_zero (mul_ne_zero hT.ne' (Real.rpow_pos_of_pos (largePairB_pos hp hT hT1) _).ne') hd
  have hh := (contDiffAt_const (c := κ * r)).div hden hn
  convert! hh.differentiableAt_one using 1

end HlawkaSchatten.AboveExponent
