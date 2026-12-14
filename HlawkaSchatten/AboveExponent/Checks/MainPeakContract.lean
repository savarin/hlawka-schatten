/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainFloorContract
/-! # Original capped/capped/plain DDD peak signatures
Every original beta enclosure, column multiplier, fee, request and target is retained.
-/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.Support Checks.MainLow Checks.MainFloor

def peakKnotBeta : Fin 5 → ℚ :=
  ![44539373589/68719476736,46262272393/68719476736,24357933695/34359738368,
    6446935719/8589934592,13844201853/17179869184]

structure PeakParameters where
  cell : ℕ
  vertex : ℕ
  point : Fin 3 → ℚ
  xyz : Fin 3 → ℚ
  d : Fin 3 → ℚ
  e : Fin 4 → ℚ

def PeakParameters.theta (P : PeakParameters) (k : Fin 5) (i : Fin 3) : ℚ :=
  curveKnotL k*P.xyz i

def PeakParameters.C (P : PeakParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) : ℚ :=
  ![P.theta k i,
    P.point 0*(if i=0 then P.theta k i else 1-P.theta k i),
    P.point 1*(if i=1 then P.theta k i else 1-P.theta k i),
    P.point 2*(if i=2 then P.theta k i else 1-P.theta k i)] j

def PeakParameters.multiplier (P : PeakParameters) (k : Fin 5) (i : Fin 3) : ℚ :=
  P.d i/curveKnotS k+1/10

def PeakParameters.fee (P : PeakParameters) (k : Fin 5) : ℚ :=
  mainKnotFee curveKnotL k*(∑ i : Fin 3,P.xyz i*((∑ j : Fin 3,P.point j)-P.point i))

def PeakParameters.scalar (P : PeakParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) :
    RequestSignature :=
  ⟨mainKnotK k,mainKnotR k,P.C k j i,
    (if j=0 then curveKnotL k else 2-curveKnotL k)*P.multiplier k i,
    P.e j*(if i=2 then peakKnotBeta k else 1),0,(if j=0 then 2 else mainInputCap k),
    (if i=2 then .plain else .capped)⟩

def PeakParameters.branch (P : PeakParameters) (k : Fin 5) (i : Fin 3) : BranchSignature :=
  ⟨2*P.multiplier k i,List.ofFn (fun j : Fin 4 => P.scalar k j i)⟩

def PeakParameters.expectedSignature (P : PeakParameters) (k : Fin 5) : RowSignature :=
  ⟨P.fee k,(2-curveKnotL k)*(∑ i : Fin 3,P.point i)+curveKnotL k+(∑ j : Fin 4,P.e j),
    List.ofFn (fun i : Fin 3 => [P.branch k i])⟩

def PeakParameters.Admissible (P : PeakParameters) : Prop :=
  (∀ i,0 ≤ P.xyz i) ∧ (∀ k i,P.theta k i ∈ Set.Icc (0:ℚ) 1) ∧
    (∀ i,0 ≤ P.d i) ∧ (∀ i j,2*P.d i ≤ 3*P.d j) ∧ (∀ j,0 ≤ P.e j) ∧
    (∀ i,P.point i ∈ Set.Icc (19/50:ℚ) 1) ∧ 1 ≤ ∑ i,P.point i

instance (P : PeakParameters) : Decidable P.Admissible := by
  unfold PeakParameters.Admissible
  infer_instance

def PeakParameters.check (P : PeakParameters) (k : Fin 5) (R : Row) : Bool :=
  decide (P.Admissible ∧ rowSignature R=P.expectedSignature k)

/-- Every finite original field and admissibility condition is an actual decidable proof obligation. -/
theorem PeakParameters.check_sound {P : PeakParameters} {k : Fin 5} {R : Row}
    (h : P.check k R=true) : P.Admissible ∧ rowSignature R=P.expectedSignature k :=
  of_decide_eq_true h

/-- Original beta enclosures retain their signs; their comparison with real beta is separate. -/
theorem peakKnotBeta_bounds (k : Fin 5) : 0<peakKnotBeta k ∧ peakKnotBeta k<1 := by
  fin_cases k <;> norm_num [peakKnotBeta]

end HlawkaSchatten.AboveExponent.Checks.MainPeak
