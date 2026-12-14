/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairUnitResponse
public import HlawkaSchatten.AboveExponent.Comparison.Costs

/-! # Actual three-vector normalization and support-defect identities -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

noncomputable def largePairVector (p T x y : ℝ) : Fin 3 → ℝ :=
  ![largePairB p T, T * x, T * y]

noncomputable def largePairReference (r C : ℝ) : Fin 3 → ℝ := ![C,r*C,r*C]

/-- The actual signed large-pair row is a unit three-vector. -/
theorem largePairVector_norm {p T x y : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hunit : |x| ^ p + |y| ^ p = 1) : lpNorm p (largePairVector p T x y) = 1 := by
  have hb := largePairB_pos hp hT hT1
  have hsum : largePairB p T ^ p + (T * |x|) ^ p + (T * |y|) ^ p = 1 := by
    rw [Real.mul_rpow hT.le (abs_nonneg x), Real.mul_rpow hT.le (abs_nonneg y),
      largePairB_rpow hp hT hT1]
    nlinarith only [congrArg (fun z : ℝ => T ^ p * z) hunit]
  simp only [lpNorm, largePairVector, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Real.norm_eq_abs, abs_of_pos hb, abs_mul, abs_of_pos hT, hsum, Real.one_rpow]

/-- The original normalized cyclic pair reference is an actual unit three-vector. -/
theorem largePairReference_norm {p r C : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p)) : lpNorm p (largePairReference r C) = 1 := by
  have hbase : 0 < 1 + 2 * r ^ p := by positivity
  have hC : 0 < C := by rw [hCeq]; exact Real.rpow_pos_of_pos hbase _
  have hcP : C ^ p = 1 / (1 + 2 * r ^ p) := by
    rw [hCeq, ← Real.rpow_mul hbase.le, show (-1 / p) * p = (-1 : ℝ) by field_simp [hp.ne'],
      Real.rpow_neg_one]
    rw [one_div]
  have hsum : C ^ p + (r * C) ^ p + (r * C) ^ p = 1 := by
    rw [Real.mul_rpow hr hC.le, hcP]
    field_simp [hbase.ne']
    <;> ring
  simp only [lpNorm, largePairReference, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Real.norm_eq_abs, abs_of_pos hC, abs_of_nonneg (mul_nonneg hr hC.le), hsum, Real.one_rpow]

private theorem gradient_nonneg_base {p a : ℝ} (hp : 1 < p) (ha : 0 ≤ a) :
    powerGradient p a = a ^ (p - 1) := by
  rw [powerGradient, abs_of_nonneg ha,
    ← Real.rpow_add_one' ha (show p - 2 + 1 ≠ 0 by linarith only [hp])]
  congr 1
  ring

/-- The actual forward norm support defect has the original unseparated angular formula. -/
theorem largePair_forward_defect {p r C T x y : ℝ}
    (hp : 1 < p) (hr : 0 ≤ r) (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p))
    (hT : 0 < T) (hT1 : T < 1) (hunit : |x| ^ p + |y| ^ p = 1) :
    normSupportDefect p (largePairVector p T x y) (largePairReference r C) =
      1 - C ^ (p - 1) * largePairB p T - (r * C) ^ (p - 1) * T * (x + y) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC : 0 < C := by rw [hCeq]; exact Real.rpow_pos_of_pos (by positivity) _
  rw [normSupportDefect, largePairVector_norm hp0 hT hT1 hunit, largePairReference_norm hp0 hr hCeq]
  simp only [div_one, largePairVector, largePairReference, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [gradient_nonneg_base hp hC.le, gradient_nonneg_base hp (mul_nonneg hr hC.le)]
  ring

/-- The actual reverse norm support defect retains the signed dual off-axis row. -/
theorem largePair_reverse_defect {p r C T x y : ℝ}
    (hp : 1 < p) (hr : 0 ≤ r) (hCeq : C = (1 + 2 * r ^ p) ^ (-1 / p))
    (hT : 0 < T) (hT1 : T < 1) (hunit : |x| ^ p + |y| ^ p = 1) :
    normSupportDefect p (largePairReference r C) (largePairVector p T x y) =
      1 - C * largePairB p T ^ (p - 1) -
        T ^ (p - 1) * r * C * (powerGradient p x + powerGradient p y) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb := largePairB_pos hp0 hT hT1
  rw [normSupportDefect, largePairReference_norm hp0 hr hCeq, largePairVector_norm hp0 hT hT1 hunit]
  simp only [div_one, largePairVector, largePairReference, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [gradient_nonneg_base hp hb.le, powerGradient_mul_of_pos p x hT, powerGradient_mul_of_pos p y hT]
  ring

end HlawkaSchatten.AboveExponent
