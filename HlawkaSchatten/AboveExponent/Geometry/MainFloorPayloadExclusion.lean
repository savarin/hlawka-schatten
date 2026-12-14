/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorMixedSupport
public import HlawkaSchatten.AboveExponent.Checks.MainFloorCellGuards
public import HlawkaSchatten.AboveExponent.Checks.MainFloorFullPayment
public import HlawkaSchatten.AboveExponent.Geometry.MainFloorActualArgumentDomains
public import HlawkaSchatten.AboveExponent.Geometry.MainActualTarget
/-! # Original complete floor payload excludes the SAME actual sharp triple -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainFloor Checks.MainLow

/-- All paid vertex rows give strict full-knot support after the actual same-length reconstruction. -/
theorem SharpTriple.floor_cell_knot_support {p : ℝ} (Y : SharpTriple p)
    (cell : FloorCellPayload) (w : Fin cell.vertexCount → ℝ)
    (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (hn : ∀ j,(∑ v,w v*((cell.parameters v).point j:ℝ))=lpNorm p (Y.inputs j))
    (k : Fin 5)
    (hdom : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ Y.floorNatPowerRows i j ∧
      Y.floorNatPowerRows i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    dddFloorFunctional (fun j => lpNorm p (Y.inputs j)) (fun i => (cell.xyz i:ℝ))
      (∑ v,w v*((cell.parameters v).d:ℝ)) (∑ v,w v*((cell.parameters v).e:ℝ))
      (∑ v,w v*((cell.parameters v).f:ℝ)) (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ)
      ((mainKnotFee floorKnotG k:ℝ)*dddFeeShape (fun j => lpNorm p (Y.inputs j))
        (fun i => (cell.xyz i:ℝ))) Y.floorPowerRows <
    (2-(curveKnotL k:ℝ))*(∑ j,lpNorm p (Y.inputs j))+(curveKnotL k:ℝ)+
      (∑ v,w v*((cell.parameters v).e:ℝ))+(∑ v,w v*((cell.parameters v).f:ℝ)) := by
  have h := mixed_floor_knot_strict cell.parameters (fun v => cell.rows v k) cell.xyz
    cell.sameXYZ k (fun v => cell.bindings v k) (fun v => cell.rowChecks v k)
    w (fun j => lpNorm p (Y.inputs j)) hw0 hw hn Y.floorNatPowerRows hdom
  simpa only [SharpTriple.floor_nat_power_rows_fin] using h

/-- No finite row, actual pair form, domain, angular sign, bonus or transport remains an oracle. -/
theorem SharpTriple.not_floor_cell_payload {p : ℝ} (hp : criticalExponent < p) (hp4 : p ≤ 17/4)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (cell : FloorCellPayload) (w : Fin cell.vertexCount → ℝ)
    (hw0 : ∀ v,0 ≤ w v) (hwsum : (∑ v,w v)=1)
    (hn : ∀ j,(∑ v,w v*((cell.parameters v).point j:ℝ))=lpNorm p (Y.inputs j)) : False := by
  obtain ⟨j,a,b,ha,hb,hab,ht,hcurve,hrec⟩ := main_actual_reciprocal_knots hp hp4
  let n (i : Fin 3) : ℝ := lpNorm p (Y.inputs i)
  let x (i : Fin 3) : ℝ := (cell.xyz i:ℝ)
  let d : ℝ := ∑ v,w v*((cell.parameters v).d:ℝ)
  let e : ℝ := ∑ v,w v*((cell.parameters v).e:ℝ)
  let f : ℝ := ∑ v,w v*((cell.parameters v).f:ℝ)
  let ell : ℝ := sharpReciprocal p
  let t0 : ℝ := 1/(curveKnotS (curveNext j):ℝ)
  let t1 : ℝ := 1/(curveKnotS j.castSucc:ℝ)
  let L0 : ℝ := (curveKnotL (curveNext j):ℝ)
  let L1 : ℝ := (curveKnotL j.castSucc:ℝ)
  let g0 : ℝ := (floorKnotG (curveNext j):ℝ)
  let g1 : ℝ := (floorKnotG j.castSucc:ℝ)
  let fee0 : ℝ := (mainKnotFee floorKnotG (curveNext j):ℝ)
  let fee1 : ℝ := (mainKnotFee floorKnotG j.castSucc:ℝ)
  let pairs (i : Fin 3) : ℝ := lpNorm p (stationarityPair Y.inputs i)
  let y := Y.floorPowerRows
  change 1/(p-1)=a*t0+b*t1 at ht
  change ell ≤ a*L0+b*L1 at hrec
  have hk := main_floor_knot_orders j
  have hL : L0 ≤ L1 := hk.2.2.2.1
  have hell1 : sharpReciprocal p ≤ (curveKnotL j.castSucc:ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hL ha
    have heq : a*L1+b*L1=L1 := by rw [← add_mul,hab,one_mul]
    linarith only [hrec,hm,heq]
  have hdom := Y.floor_nat_both_endpoint_domains hp hw hD j hell1
  have hu0 := Y.floor_cell_knot_support cell w hw0 hwsum hn (curveNext j) hdom.1
  have hu1 := Y.floor_cell_knot_support cell w hw0 hwsum hn j.castSucc hdom.2
  simp only [floorKnotT_reciprocal] at hu0 hu1
  have hsign := cell.mixed_coefficients_nonneg w hw0
  have horder := main_adjacent_reciprocal_order j
  have hfees := main_floor_adjacent_fee j
  have hp0 (i : Fin 3) : y i 0^(a*t0+b*t1)+n i*y i i.succ^(a*t0+b*t1)=pairs i := by
    rw [← ht]
    have h := (Y.ddd_column_pair_forms hp i (hw i) (hD i)).1
    rw [← Y.floor_rows_column_identity i] at h
    simpa only [dddFloorColumnArgs,Matrix.cons_val_zero,Matrix.cons_val_one,y,n,pairs] using h
  have hp1 (i : Fin 3) :
      n (projectionNext i)*y i (projectionNext i).succ^(a*t0+b*t1)+
      n (projectionPrev i)*y i (projectionPrev i).succ^(a*t0+b*t1)=pairs i := by
    rw [← ht]
    have h := (Y.ddd_column_pair_forms hp i (hw i) (hD i)).2
    rw [← Y.floor_rows_column_identity i] at h
    simpa only [dddFloorColumnArgs,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,y,n,pairs] using h
  have hmass (q : Fin 4) : 1 ≤ ∑ i,y i q^(1+(a*t0+b*t1)) := by
    rw [← ht]
    exact Y.floor_rows_unit_bonus hp hw hD q
  have hlo := floor_full_two_knot_lower n x pairs y ha hb hab hk.1 hk.2.2.1 hk.2.1
    (cell.xyz_real_nonneg w hw0 hwsum) (cell.theta_real_cap w hw0 hwsum (curveNext j))
    (cell.theta_real_cap w hw0 hwsum j.castSucc) (fun i => (Y.input_pos i).le)
    (Y.floor_rows_nonneg hp hw hD) (Y.floor_rows_input_le_one hp hw hD)
    horder.1 horder.2.le hp0 hp1 (fun i => Y.ddd_column_pair_upper hp i (hw i) (hD i))
    hfees.1 hfees.2 hsign.1 hsign.2.1 hsign.2.2 hL hrec
    (Y.floor_rows_budget hp hw hD) (Y.floor_rows_common_order hp hw hD) (hmass 2) (hmass 3)
  let F0 := dddFloorFunctional n x d e f t0 L0 g0 (fee0*dddFeeShape n x) y
  let F1 := dddFloorFunctional n x d e f t1 L1 g1 (fee1*dddFeeShape n x) y
  let S := ∑ i,n i
  let T0 := (2-L0)*S+L0+e+f
  let T1 := (2-L1)*S+L1+e+f
  have hup : a*F0+b*F1<a*T0+b*T1 := by
    have hh := original_finite_strict_weighted_bounds (![a,b]:Fin 2 → ℝ)
      (![F0,F1]:Fin 2 → ℝ) (![T0,T1]:Fin 2 → ℝ)
      (by intro i;fin_cases i;exact ha;exact hb)
      (by simpa [Fin.sum_univ_two] using hab)
      (by intro i;fin_cases i;exact hu0;exact hu1)
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hh
  have hS : 1 ≤ S := by
    simpa only [S,n,Fin.sum_univ_three,inputSizeSum] using Y.input_sum_gt_one.le
  have htarget := two_knot_target_upper (E:=e+f) hab hS hrec
  have hpair : (∑ i,pairs i)=(2-ell)*S+ell := by
    simpa only [pairs,S,n,Fin.sum_univ_three,inputSizeSum,ell] using Y.pair_sum_eq_original_target
  change (∑ i,pairs i)+e+f ≤ a*F0+b*F1 at hlo
  have htarget' : a*T0+b*T1 ≤ (2-ell)*S+ell+(e+f) := by
    simpa only [T0,T1,add_assoc] using htarget
  rw [hpair] at hlo
  linarith only [hlo,hup,htarget']

end HlawkaSchatten.AboveExponent
