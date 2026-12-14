/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.MainFloorValue
public import HlawkaSchatten.AboveExponent.Calculus.TwoKnotVaryingPowers

/-! # Original floor full functional at every literal closed knot -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow

noncomputable def floorKnotT (k : Fin 5) : ℝ := (mainKnotR k:ℝ)/(mainKnotK k:ℝ)
def floorChoose (_ : ℕ) : ℕ := 0

noncomputable def FloorParameters.realC (P : FloorParameters) (g : ℝ) (j : Fin 4) (i : Fin 3) : ℝ :=
  ![g*(P.xyz i:ℝ),
    (P.point 0:ℝ)*(if i=0 then g*(P.xyz i:ℝ) else 1-g*(P.xyz i:ℝ)),
    (P.point 1:ℝ)*(if i=1 then g*(P.xyz i:ℝ) else 1-g*(P.xyz i:ℝ)),
    (P.point 2:ℝ)*(if i=2 then g*(P.xyz i:ℝ) else 1-g*(P.xyz i:ℝ))] j

noncomputable def FloorParameters.scalarFunctional (P : FloorParameters)
    (t L g : ℝ) (i : Fin 3) (j : Fin 4) (y : ℝ) : ℝ :=
  (P.realC g j i+(P.bonus j:ℝ)*y)*y^t-
    (if j=0 then L else 2-L)*(t*(P.d:ℝ)+1/20)*y

noncomputable def FloorParameters.dFunctional (P : FloorParameters)
    (t L g : ℝ) (i : Fin 3) (y : ℕ → ℝ) : ℝ :=
  2*(t*(P.d:ℝ)+1/20)+∑ j : Fin 4,P.scalarFunctional t L g i j (y j.val)

noncomputable def FloorParameters.functional (P : FloorParameters)
    (t L g fee : ℝ) (y : ℕ → ℕ → ℝ) : ℝ :=
  fee+∑ i : Fin 3,P.dFunctional t L g i (y i.val)

/-- The original reduced exponent is exactly the reciprocal knot parameter. -/
theorem floorKnotT_reciprocal (k : Fin 5) : floorKnotT k=1/(curveKnotS k:ℝ) := by
  fin_cases k <;> norm_num [floorKnotT,mainKnotK,mainKnotR,curveKnotS]

/-- The same g-scaled coefficient matrix is used in the literal and real functionals. -/
theorem FloorParameters.realC_knot (P : FloorParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) :
    P.realC (floorKnotG k:ℝ) j i=(P.C k j i:ℝ) := by
  fin_cases j <;> fin_cases i <;>
    norm_num [FloorParameters.realC,FloorParameters.C,FloorParameters.theta,Rat.cast_mul,Rat.cast_sub]

/-- The original common multiplier keeps its exact constant and knot parameter. -/
theorem FloorParameters.multiplier_cast (P : FloorParameters) (k : Fin 5) :
    (P.multiplier k:ℝ)=floorKnotT k*(P.d:ℝ)+1/20 := by
  fin_cases k <;> norm_num [FloorParameters.multiplier,floorKnotT,mainKnotK,mainKnotR,curveKnotS,
    Rat.cast_add,Rat.cast_div] <;> ring

/-- Every scalar request, including zero entries, has exactly its original real value. -/
theorem FloorParameters.scalar_knot_value (P : FloorParameters) (k : Fin 5)
    (j : Fin 4) (i : Fin 3) (y : ℝ) :
    (P.scalar k j i).value y=P.scalarFunctional (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ) i j y := by
  simp only [FloorParameters.scalar,RequestSignature.value,plainValue]
  rw [← P.realC_knot k j i]
  by_cases hj : j=0 <;>
    simp [FloorParameters.scalarFunctional,hj,Rat.cast_mul,Rat.cast_sub,P.multiplier_cast,floorKnotT]

/-- All four original children and their full common angular offset are retained. -/
theorem FloorParameters.branch_knot_value (P : FloorParameters) (k : Fin 5)
    (i : Fin 3) (y : ℕ → ℝ) :
    (P.branch k i).value y=P.dFunctional (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ) i y := by
  norm_num [FloorParameters.branch,BranchSignature.value,FloorParameters.dFunctional,
    FloorParameters.scalar_knot_value,P.multiplier_cast,Finset.sum_range_succ,Fin.sum_univ_succ,Rat.cast_mul] <;> ring

/-- The entire literal floor row is the SAME full functional at every closed knot. -/
theorem FloorParameters.functional_knot_value (P : FloorParameters) (k : Fin 5)
    (y : ℕ → ℕ → ℝ) :
    (P.expectedSignature k).value floorChoose y=
      P.functional (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ) (P.fee k:ℝ) y := by
  norm_num [FloorParameters.expectedSignature,RowSignature.value,floorChoose,
    FloorParameters.functional,FloorParameters.branch_knot_value,Finset.sum_range_succ,Fin.sum_univ_succ] <;> ring

end HlawkaSchatten.AboveExponent.Checks.MainFloor
