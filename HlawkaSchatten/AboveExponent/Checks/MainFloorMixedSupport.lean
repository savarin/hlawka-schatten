/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorArgumentDomains
public import HlawkaSchatten.AboveExponent.Checks.MainFloorMixture
public import HlawkaSchatten.AboveExponent.Geometry.MainVertexWeights
/-! # Strict full-knot support after the SAME actual length reconstruction -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow

theorem FloorParameters.target_cast (P : FloorParameters) (k : Fin 5) :
    ((P.expectedSignature k).target:ℝ)=(2-(curveKnotL k:ℝ))*(∑ j : Fin 3,(P.point j:ℝ))+
      (curveKnotL k:ℝ)+(P.e:ℝ)+(P.f:ℝ) := by
  norm_num [FloorParameters.expectedSignature,Fin.sum_univ_three,Rat.cast_add,Rat.cast_sub,Rat.cast_mul]

theorem FloorParameters.fee_cast (P : FloorParameters) (k : Fin 5) :
    (P.fee k:ℝ)=(mainKnotFee floorKnotG k:ℝ)*
      dddFeeShape (fun j => (P.point j:ℝ)) (fun i => (P.xyz i:ℝ)) := by
  norm_num [FloorParameters.fee,dddFeeShape,Fin.sum_univ_three,Rat.cast_add,Rat.cast_sub,Rat.cast_mul]

/-- This is a support bound for every complete vertex row; finite checks are actual proof arguments. -/
theorem mixed_floor_knot_strict {ι : Type*} [Fintype ι]
    (P : ι → FloorParameters) (rows : ι → Row) (xyz : Fin 3 → ℚ)
    (sameXYZ : ∀ v,(P v).xyz=xyz) (k : Fin 5)
    (hbind : ∀ v,(P v).check k (rows v)=true) (hcheck : ∀ v,(rows v).check=true)
    (w : ι → ℝ) (bar : Fin 3 → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (hn : ∀ j,(∑ v,w v*((P v).point j:ℝ))=bar j) (y : ℕ → ℕ → ℝ)
    (hY : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ y i j ∧ y i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    dddFloorFunctional bar (fun i => (xyz i:ℝ)) (∑ v,w v*((P v).d:ℝ))
      (∑ v,w v*((P v).e:ℝ)) (∑ v,w v*((P v).f:ℝ))
      (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ)
      ((mainKnotFee floorKnotG k:ℝ)*dddFeeShape bar (fun i => (xyz i:ℝ)))
      (fun i j => y i.val j.val) <
      (2-(curveKnotL k:ℝ))*(∑ j,bar j)+(curveKnotL k:ℝ)+
        (∑ v,w v*((P v).e:ℝ))+(∑ v,w v*((P v).f:ℝ)) := by
  let n (v : ι) (j : Fin 3) : ℝ := ((P v).point j:ℝ)
  let e (v : ι) : ℝ := ((P v).e:ℝ)
  let f (v : ι) : ℝ := ((P v).f:ℝ)
  let d (v : ι) : ℝ := ((P v).d:ℝ)
  let x (i : Fin 3) : ℝ := (xyz i:ℝ)
  have hstrict (v : ι) :
      dddFloorFunctional (n v) x (d v) (e v) (f v) (floorKnotT k)
        (curveKnotL k:ℝ) (floorKnotG k:ℝ) ((P v).fee k:ℝ) (fun i j => y i.val j.val) <
      (2-(curveKnotL k:ℝ))*(∑ j,n v j)+(curveKnotL k:ℝ)+e v+f v := by
    have h := FloorParameters.functional_checked_support (hbind v) (hcheck v) y hY
    rw [(P v).functional_eq_ddd,(P v).target_cast,sameXYZ v] at h
    exact h
  have hupper := original_finite_strict_weighted_bounds w _ _ hw0 hw hstrict
  have hmix := weighted_ddd_floor_functional w n bar x d e f (fun v => ((P v).fee k:ℝ))
    (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ) (fun i j => y i.val j.val) hw hn
  have htarget := weighted_ddd_target w n bar e f (curveKnotL k:ℝ) hw hn
  have hfee : (∑ v,w v*((P v).fee k:ℝ))=(mainKnotFee floorKnotG k:ℝ)*dddFeeShape bar x := by
    have hv (v : ι) : ((P v).fee k:ℝ)=(mainKnotFee floorKnotG k:ℝ)*dddFeeShape (n v) x := by
      simpa only [sameXYZ v,n,x] using (P v).fee_cast k
    simp_rw [hv]
    calc
      _ = (mainKnotFee floorKnotG k:ℝ)*(∑ v,w v*dddFeeShape (n v) x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [weighted_ddd_fee_shape w n bar x hn]
  rw [hmix,htarget,hfee] at hupper
  exact hupper

end HlawkaSchatten.AboveExponent.Checks.MainFloor
