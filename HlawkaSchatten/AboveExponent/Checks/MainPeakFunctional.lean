/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakContract
public import HlawkaSchatten.AboveExponent.Checks.MainFloorDecomposition
/-! # Original complete capped/capped/plain peak functional at all closed knots -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor

noncomputable def PeakParameters.realC (P : PeakParameters) (L : ℝ) (j : Fin 4) (i : Fin 3) : ℝ :=
  dddCoefficient (fun j => (P.point j:ℝ)) (fun i => (P.xyz i:ℝ)) L j i
noncomputable def PeakParameters.bonusFunctional (P : PeakParameters) (t beta : ℝ)
    (i : Fin 3) (j : Fin 4) (y : ℝ) : ℝ :=
  (P.e j:ℝ)*(if i=2 then beta*y^(1+t) else min 1 (y^(1+t)))
noncomputable def PeakParameters.scalarFunctional (P : PeakParameters) (t L beta : ℝ)
    (i : Fin 3) (j : Fin 4) (y : ℝ) : ℝ :=
  P.realC L j i*y^t-(if j=0 then L else 2-L)*(t*(P.d i:ℝ)+1/10)*y+
    P.bonusFunctional t beta i j y
noncomputable def PeakParameters.dFunctional (P : PeakParameters) (t L beta : ℝ)
    (i : Fin 3) (y : ℕ → ℝ) : ℝ :=
  2*(t*(P.d i:ℝ)+1/10)+∑ j : Fin 4,P.scalarFunctional t L beta i j (y j.val)
noncomputable def PeakParameters.functional (P : PeakParameters) (t L beta fee : ℝ)
    (y : ℕ → ℕ → ℝ) : ℝ :=
  fee+∑ i : Fin 3,P.dFunctional t L beta i (y i.val)

theorem peak_knot_t_pos (k : Fin 5) : 0<floorKnotT k := by
  fin_cases k <;> norm_num [floorKnotT,mainKnotK,mainKnotR]

/-- The real coefficient is the exact recorded g=L coefficient at all5knots. -/
theorem PeakParameters.realC_knot (P : PeakParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) :
    P.realC (curveKnotL k:ℝ) j i=(P.C k j i:ℝ) := by
  fin_cases j <;> fin_cases i <;>
    norm_num [PeakParameters.realC,dddCoefficient,PeakParameters.C,PeakParameters.theta,
      Rat.cast_mul,Rat.cast_sub]

theorem PeakParameters.multiplier_cast (P : PeakParameters) (k : Fin 5) (i : Fin 3) :
    (P.multiplier k i:ℝ)=floorKnotT k*(P.d i:ℝ)+1/10 := by
  fin_cases k <;> norm_num [PeakParameters.multiplier,floorKnotT,mainKnotK,mainKnotR,curveKnotS,
    Rat.cast_add,Rat.cast_div] <;> ring

/-- The original two capped modes and last plain discount retain their complete values, including y=0. -/
theorem PeakParameters.scalar_knot_value (P : PeakParameters) (k : Fin 5)
    (j : Fin 4) (i : Fin 3) (y : ℝ) (hy : 0 ≤ y) :
    (P.scalar k j i).value y=P.scalarFunctional (floorKnotT k) (curveKnotL k:ℝ)
      (peakKnotBeta k:ℝ) i j y := by
  have hpow := ddd_floor_plain_power (peak_knot_t_pos k) hy
  dsimp only [floorKnotT] at hpow
  by_cases hi : i=2 <;> by_cases hj : j=0 <;>
    simp [PeakParameters.scalar,RequestSignature.value,plainValue,cappedValue,
      PeakParameters.scalarFunctional,PeakParameters.bonusFunctional,hi,hj,
      P.realC_knot,P.multiplier_cast,floorKnotT,Rat.cast_mul,Rat.cast_sub] <;>
    (try rw [← hpow]) <;> ring

/-- All four scalar children and their original per-column multiplier offset are retained. -/
theorem PeakParameters.branch_knot_value (P : PeakParameters) (k : Fin 5) (i : Fin 3)
    (y : ℕ → ℝ) (hy : ∀ j : Fin 4,0 ≤ y j.val) :
    (P.branch k i).value y=P.dFunctional (floorKnotT k) (curveKnotL k:ℝ) (peakKnotBeta k:ℝ) i y := by
  have h0 := P.scalar_knot_value k 0 i (y 0) (hy 0)
  have h1 := P.scalar_knot_value k 1 i (y 1) (hy 1)
  have h2 := P.scalar_knot_value k 2 i (y 2) (hy 2)
  have h3 := P.scalar_knot_value k 3 i (y 3) (hy 3)
  norm_num [PeakParameters.branch,BranchSignature.value,PeakParameters.dFunctional,h0,h1,h2,h3,
    P.multiplier_cast,Finset.sum_range_succ,Fin.sum_univ_succ,Rat.cast_mul] <;> ring

/-- The exact full literal row equals the full original real peak functional on every original input. -/
theorem PeakParameters.functional_knot_value (P : PeakParameters) (k : Fin 5)
    (y : ℕ → ℕ → ℝ) (hy : ∀ (i : Fin 3) (j : Fin 4),0 ≤ y i.val j.val) :
    (P.expectedSignature k).value floorChoose y=
      P.functional (floorKnotT k) (curveKnotL k:ℝ) (peakKnotBeta k:ℝ) (P.fee k:ℝ) y := by
  have h0 := P.branch_knot_value k 0 (y 0) (hy 0)
  have h1 := P.branch_knot_value k 1 (y 1) (hy 1)
  have h2 := P.branch_knot_value k 2 (y 2) (hy 2)
  norm_num [PeakParameters.expectedSignature,RowSignature.value,floorChoose,
    PeakParameters.functional,h0,h1,h2,Finset.sum_range_succ,Fin.sum_univ_succ] <;> ring

end HlawkaSchatten.AboveExponent.Checks.MainPeak
