/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorFunctional
public import HlawkaSchatten.AboveExponent.Calculus.WeightedDddFields
/-! # Same length-first mixture of the complete original floor functional -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open scoped BigOperators

noncomputable def dddFloorBonus (e f : ℝ) : Fin 4 → ℝ := ![0,0,e,f]
noncomputable def dddFloorScalar (n xyz : Fin 3 → ℝ) (d e f t L g : ℝ)
    (i : Fin 3) (j : Fin 4) (y : ℝ) : ℝ :=
  (dddCoefficient n xyz g j i+dddFloorBonus e f j*y)*y^t-
    (if j=0 then L else 2-L)*(t*d+1/20)*y
noncomputable def dddFloorFunctional (n xyz : Fin 3 → ℝ) (d e f t L g fee : ℝ)
    (y : Fin 3 → Fin 4 → ℝ) : ℝ :=
  fee+∑ i : Fin 3,(2*(t*d+1/20)+∑ j : Fin 4,dddFloorScalar n xyz d e f t L g i j (y i j))

/-- The original literal functional is this full real expression, with every term retained. -/
theorem Checks.MainFloor.FloorParameters.functional_eq_ddd (P : Checks.MainFloor.FloorParameters)
    (t L g fee : ℝ) (y : ℕ → ℕ → ℝ) :
    P.functional t L g fee y=dddFloorFunctional (fun j => (P.point j:ℝ))
      (fun i => (P.xyz i:ℝ)) (P.d:ℝ) (P.e:ℝ) (P.f:ℝ) t L g fee (fun i j => y i.val j.val) := by
  have hbonus (j : Fin 4) : (P.bonus j:ℝ)=dddFloorBonus (P.e:ℝ) (P.f:ℝ) j := by
    fin_cases j <;> norm_num [Checks.MainFloor.FloorParameters.bonus,dddFloorBonus]
  simp only [Checks.MainFloor.FloorParameters.functional,
    Checks.MainFloor.FloorParameters.dFunctional,Checks.MainFloor.FloorParameters.scalarFunctional,
    dddFloorFunctional,dddFloorScalar,hbonus]
  rfl

/-- Bonus coefficients use exactly the same weights as the own lengths. -/
theorem weighted_ddd_floor_bonus {ι : Type*} [Fintype ι] (w e f : ι → ℝ) (j : Fin 4) :
    (∑ v,w v*dddFloorBonus (e v) (f v) j)=
      dddFloorBonus (∑ v,w v*e v) (∑ v,w v*f v) j := by
  fin_cases j <;> simp [dddFloorBonus]

/-- Every scalar child commutes with the same mixture BEFORE any pair interpolation. -/
theorem weighted_ddd_floor_scalar {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n : ι → Fin 3 → ℝ) (bar xyz : Fin 3 → ℝ) (d e f : ι → ℝ) (t L g : ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j)
    (i : Fin 3) (j : Fin 4) (y : ℝ) :
    (∑ v,w v*dddFloorScalar (n v) xyz (d v) (e v) (f v) t L g i j y)=
      dddFloorScalar bar xyz (∑ v,w v*d v) (∑ v,w v*e v) (∑ v,w v*f v) t L g i j y := by
  have hc := weighted_ddd_coefficient w n bar xyz g hw hn j i
  have he := weighted_ddd_floor_bonus w e f j
  have hd : (∑ v,w v*(t*d v+1/20))=t*(∑ v,w v*d v)+1/20 := by
    simp only [mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hw,one_mul]
    rw [Finset.mul_sum]
    apply congrArg (fun z : ℝ => z+1/20)
    apply Finset.sum_congr rfl
    intro v _
    ring
  dsimp only [dddFloorScalar]
  calc
    _ = (∑ v,w v*dddCoefficient (n v) xyz g j i)*y^t+
        (∑ v,w v*dddFloorBonus (e v) (f v) j)*y*y^t-
        (if j=0 then L else 2-L)*(∑ v,w v*(t*d v+1/20))*y := by
      simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by rw [hc,he,hd];ring

/-- The complete scalar forest, all three common offsets and the fee share one length mixture. -/
theorem weighted_ddd_floor_functional {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n : ι → Fin 3 → ℝ) (bar xyz : Fin 3 → ℝ) (d e f fee : ι → ℝ)
    (t L g : ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j) :
    (∑ v,w v*dddFloorFunctional (n v) xyz (d v) (e v) (f v) t L g (fee v) y)=
      dddFloorFunctional bar xyz (∑ v,w v*d v) (∑ v,w v*e v) (∑ v,w v*f v)
        t L g (∑ v,w v*fee v) y := by
  have hd : (∑ v,w v*(2*(t*d v+1/20)))=2*(t*(∑ v,w v*d v)+1/20) := by
    calc
      _ = 2*t*(∑ v,w v*d v)+(2/20)*(∑ v,w v) := by
        simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [hw];ring
  have hsum {κ : Type} [Fintype κ] (A : ι → ℝ) (B : ι → κ → ℝ) :
      (∑ v,w v*(A v+∑ j,B v j))=(∑ v,w v*A v)+∑ j,∑ v,w v*B v j := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hi (i : Fin 3) :
      (∑ v,w v*(2*(t*d v+1/20)+∑ j : Fin 4,
        dddFloorScalar (n v) xyz (d v) (e v) (f v) t L g i j (y i j)))=
      2*(t*(∑ v,w v*d v)+1/20)+∑ j : Fin 4,
        dddFloorScalar bar xyz (∑ v,w v*d v) (∑ v,w v*e v) (∑ v,w v*f v) t L g i j (y i j) := by
    rw [hsum (fun v => 2*(t*d v+1/20))
      (fun v (j : Fin 4) => dddFloorScalar (n v) xyz (d v) (e v) (f v) t L g i j (y i j)),hd]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact weighted_ddd_floor_scalar w n bar xyz d e f t L g hw hn i j (y i j)
  change (∑ v,w v*(fee v+∑ i : Fin 3,_))=(∑ v,w v*fee v)+∑ i : Fin 3,_
  rw [hsum fee (fun v (i : Fin 3) => 2*(t*d v+1/20)+∑ j : Fin 4,
    dddFloorScalar (n v) xyz (d v) (e v) (f v) t L g i j (y i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact hi i

end HlawkaSchatten.AboveExponent
