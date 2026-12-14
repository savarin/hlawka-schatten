/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Checks.MainLowContract
public import HlawkaSchatten.AboveExponent.Checks.CurveTrial

/-! # Original separate-g DDD floor signatures
Every coefficient, exponent, domain, mode, offset, target and fee is retained.
The floor g values are separate from L. No peak or alternative-g model is substituted.
-/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow

def mainKnotK : Fin 5 → ℕ := ![41,19,11,13,13]
def mainKnotR : Fin 5 → ℕ := ![24,10,5,5,4]
def floorKnotG : Fin 5 → ℚ := ![1,19/20,17/20,3/4,31/50]
def mainInputCap : Fin 5 → ℚ :=
  ![1,1,1/(2-(9457/10000)),1/(2-(8627/10000)),1/(2-(383/500))]

def twoKnotFee (h H : ℚ) : ℚ := (h-H)^2/(8*min h H)
def mainKnotFee (g : Fin 5 → ℚ) : Fin 5 → ℚ :=
  ![twoKnotFee (g 0) (g 1),
    max (twoKnotFee (g 1) (g 0)) (twoKnotFee (g 1) (g 2)),
    max (twoKnotFee (g 2) (g 1)) (twoKnotFee (g 2) (g 3)),
    max (twoKnotFee (g 3) (g 2)) (twoKnotFee (g 3) (g 4)),
    twoKnotFee (g 4) (g 3)]

structure FloorParameters where
  cell : ℕ
  vertex : ℕ
  point : Fin 3 → ℚ
  xyz : Fin 3 → ℚ
  d : ℚ
  e : ℚ
  f : ℚ

def FloorParameters.theta (P : FloorParameters) (k : Fin 5) (i : Fin 3) : ℚ :=
  floorKnotG k * P.xyz i

def FloorParameters.C (P : FloorParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) : ℚ :=
  ![P.theta k i,
    P.point 0*(if i=0 then P.theta k i else 1-P.theta k i),
    P.point 1*(if i=1 then P.theta k i else 1-P.theta k i),
    P.point 2*(if i=2 then P.theta k i else 1-P.theta k i)] j

def FloorParameters.bonus (P : FloorParameters) : Fin 4 → ℚ := ![0,0,P.e,P.f]
def FloorParameters.multiplier (P : FloorParameters) (k : Fin 5) : ℚ :=
  P.d/curveKnotS k+1/20

def FloorParameters.fee (P : FloorParameters) (k : Fin 5) : ℚ :=
  mainKnotFee floorKnotG k * (∑ i : Fin 3, P.xyz i*((∑ j : Fin 3,P.point j)-P.point i))

def FloorParameters.scalar (P : FloorParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) :
    RequestSignature :=
  ⟨mainKnotK k,mainKnotR k,P.C k j i,
    (if j=0 then curveKnotL k else 2-curveKnotL k)*P.multiplier k,
    P.bonus j,0,(if j=0 then 2 else mainInputCap k),.plain⟩

def FloorParameters.branch (P : FloorParameters) (k : Fin 5) (i : Fin 3) : BranchSignature :=
  ⟨2*P.multiplier k,List.ofFn (fun j : Fin 4 => P.scalar k j i)⟩

def FloorParameters.expectedSignature (P : FloorParameters) (k : Fin 5) : RowSignature :=
  ⟨P.fee k,(2-curveKnotL k)*(∑ i : Fin 3,P.point i)+curveKnotL k+P.e+P.f,
    List.ofFn (fun i : Fin 3 => [P.branch k i])⟩

def FloorParameters.Admissible (P : FloorParameters) : Prop :=
  (∀ i,0 ≤ P.xyz i) ∧ (∀ k i,P.theta k i ∈ Set.Icc (0:ℚ) 1) ∧
    0 ≤ P.d ∧ 0 ≤ P.e ∧ 0 ≤ P.f ∧
    (∀ i,P.point i ∈ Set.Icc (0:ℚ) 1) ∧ 1 ≤ ∑ i,P.point i

instance (P : FloorParameters) : Decidable P.Admissible := by
  unfold FloorParameters.Admissible
  infer_instance

def FloorParameters.check (P : FloorParameters) (k : Fin 5) (R : Row) : Bool :=
  decide (P.Admissible ∧ rowSignature R=P.expectedSignature k)

/-- The finite correspondence pays every original floor field and every finite admissibility guard. -/
theorem FloorParameters.check_sound {P : FloorParameters} {k : Fin 5} {R : Row}
    (h : P.check k R=true) : P.Admissible ∧ rowSignature R=P.expectedSignature k :=
  of_decide_eq_true h

/-- Exact knot arithmetic retains the original reduced exponent pairs at all five knots. -/
theorem mainKnot_exponent_identity (k : Fin 5) :
    (mainKnotK k:ℚ)/(mainKnotR k:ℚ)=curveKnotS k ∧ 0<mainKnotR k := by
  fin_cases k <;> norm_num [mainKnotK,mainKnotR,curveKnotS]

end HlawkaSchatten.AboveExponent.Checks.MainFloor
