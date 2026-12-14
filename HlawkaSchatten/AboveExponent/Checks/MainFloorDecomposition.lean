/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorMixture
public import HlawkaSchatten.AboveExponent.Calculus.TwoKnotColumnPayment
public import HlawkaSchatten.AboveExponent.Geometry.ColumnHeadCoordinates
/-! # Exact linear, plain-bonus and common-offset decomposition -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry

noncomputable def dddFloorColumnArgs (y : Fin 3 → Fin 4 → ℝ) (i : Fin 3) : Fin 4 → ℝ :=
  ![y i 0,y i i.succ,y i (projectionNext i).succ,y i (projectionPrev i).succ]
noncomputable def dddFloorLinear (n xyz : Fin 3 → ℝ) (g t : ℝ)
    (y : Fin 3 → Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 3,∑ j : Fin 4,dddCoefficient n xyz g j i*y i j^t

/-- One original global-index column is exactly the same ordered four-term column. -/
theorem ddd_floor_column_reindex (n xyz : Fin 3 → ℝ) (g t : ℝ)
    (y : Fin 3 → Fin 4 → ℝ) (i : Fin 3) :
    (∑ j : Fin 4,dddCoefficient n xyz g j i*y i j^t)=
      dddLinearColumn g (xyz i) (n i) (n (projectionNext i)) (n (projectionPrev i))
        (dddFloorColumnArgs y i) t := by
  fin_cases i <;> simp [dddCoefficient,dddLinearColumn,dddFloorColumnArgs,
    Fin.sum_univ_four,projectionNext,projectionPrev] <;> ring <;> simp

/-- Zero angular entries are included: the exponent identity requires only t>0. -/
theorem ddd_floor_plain_power {t y : ℝ} (ht : 0<t) (hy : 0 ≤ y) : y*y^t=y^(1+t) := by
  rw [Real.rpow_add' hy (by linarith only [ht] : (1:ℝ)+t ≠ 0),Real.rpow_one]

/-- Every original term is retained, including the full multiplier correction and both plain row bonuses. -/
theorem ddd_floor_functional_decomposition (n xyz : Fin 3 → ℝ) (d e f t L g fee : ℝ)
    (y : Fin 3 → Fin 4 → ℝ) (ht : 0<t) (hy : ∀ i j,0 ≤ y i j) :
    dddFloorFunctional n xyz d e f t L g fee y=
      fee+dddFloorLinear n xyz g t y+
        e*(∑ i,y i 2^(1+t))+f*(∑ i,y i 3^(1+t))+
        (6*(t*d+1/20)-(t*d+1/20)*(L*(∑ i,y i 0)+
          (2-L)*(∑ i,(y i 1+y i 2+y i 3)))) := by
  have he (i : Fin 3) := ddd_floor_plain_power ht (hy i 2)
  have hf (i : Fin 3) := ddd_floor_plain_power ht (hy i 3)
  rw [dddFloorFunctional,dddFloorLinear]
  simp only [Fin.sum_univ_three,Fin.sum_univ_four,dddFloorScalar,dddFloorBonus,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  norm_num only [Fin.reduceFinMk,ite_true,ite_false,zero_mul,zero_add,one_ne_zero,
    show (2:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 0 by decide]
  rw [← he 0,← he 1,← he 2,← hf 0,← hf 1,← hf 2]
  ring

end HlawkaSchatten.AboveExponent
