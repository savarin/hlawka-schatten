/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.Support
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.NormNum

/-!
# Original low MAIN coefficient correspondence

This signature checks every coefficient, offset, domain, exponent,
mode and list length against the original physical support formulas.
Already checked scalar bounds are retained in the original row.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support

structure RequestSignature where
  k : ℕ
  r : ℕ
  c : ℚ
  d : ℚ
  e : ℚ
  lo : ℚ
  hi : ℚ
  mode : ScalarMode
  deriving DecidableEq

structure BranchSignature where
  offset : ℚ
  requests : List RequestSignature
  deriving DecidableEq

structure RowSignature where
  fee : ℚ
  target : ℚ
  columns : List (List BranchSignature)
  deriving DecidableEq

def requestSignature (R : ScalarRequest) : RequestSignature :=
  ⟨R.k, R.r, R.c, R.d, R.e, R.lo, R.hi, R.mode⟩

def branchSignature (B : Branch) : BranchSignature :=
  ⟨B.offset, B.requests.map requestSignature⟩

def rowSignature (R : Row) : RowSignature :=
  ⟨R.fee, R.target, R.columns.map (fun c => c.branches.map branchSignature)⟩

inductive ProjectionKind where
  | low
  | high
  | whole
  deriving DecidableEq

structure LowParameters where
  cell : ℕ
  vertex : ℕ
  kind : ProjectionKind
  point : Fin 3 → ℚ
  theta : Fin 3 → ℚ
  weights : Fin 9 → ℚ

def LowParameters.e (P : LowParameters) : Fin 4 → ℚ :=
  ![P.weights 4, P.weights 5, P.weights 6, P.weights 7]

def LowParameters.u (P : LowParameters) : ℚ := P.weights 8

def LowParameters.C (P : LowParameters) (j : Fin 4) (i : Fin 3) : ℚ :=
  ![P.theta i, P.point 0 * (if i = 0 then P.theta i else 1 - P.theta i),
    P.point 1 * (if i = 1 then P.theta i else 1 - P.theta i),
    P.point 2 * (if i = 2 then P.theta i else 1 - P.theta i) + P.u] j

def knotS (knot : ℕ) : ℚ := if knot = 0 then 17 / 10 else 2

def knotL (knot : ℕ) : ℚ := if knot = 0 then 20057 / 20000 else 18347 / 20000

def knotK (knot : ℕ) : ℕ := if knot = 0 then 17 else 2

def knotR (knot : ℕ) : ℕ := if knot = 0 then 10 else 1

def LowParameters.endpoints (P : LowParameters) : Fin 2 → ℚ :=
  match P.kind with
  | .low => ![0, 1 / 9]
  | .high => ![1 / 9, 1]
  | .whole => ![0, 1]

def LowParameters.scalar (P : LowParameters) (knot : ℕ)
    (j : Fin 4) (i : Fin 3) (D lo hi : ℚ) : RequestSignature :=
  ⟨knotK knot, knotR knot, P.C j i,
    (if j = 0 then knotL knot else 2 - knotL knot) * D, P.e j, lo, hi, .capped⟩

def LowParameters.dBranch (P : LowParameters) (knot : ℕ) (i : Fin 3) (d : ℚ) : BranchSignature :=
  let D := d / knotS knot
  ⟨2 * D, List.ofFn (fun j : Fin 4 => P.scalar knot j i D 0 (if j = 0 then 2 else 1))⟩

def LowParameters.tBranch (P : LowParameters) (knot : ℕ) (rho : ℚ) : BranchSignature :=
  if rho = 1 then
    ⟨(∑ j : Fin 4, P.C j 2) - 2 * P.C 3 2 + P.e 0 + P.e 1 + P.e 2, []⟩
  else
    let D := (if rho = 0 then P.weights 2 else P.weights 3) / knotS knot
    let lower := if rho = 0 then 0 else (1 - (11 / 5 : ℚ) * (1 / knotS knot - 1 / 2)) / 3
    ⟨(2 + (2 - knotL knot) * rho) * D - P.C 3 2 * lower,
      List.ofFn (fun j : Fin 3 => P.scalar knot j.castSucc 2 D rho 1)⟩

def LowParameters.expectedSignature (P : LowParameters) (knot : ℕ) : RowSignature :=
  let S := ∑ j : Fin 3, P.point j
  let eps : ℚ := 9 / 2500
  ⟨0, (2 - knotL knot - eps) * S + knotL knot + eps + (∑ j : Fin 4, P.e j) + P.u,
    [[P.dBranch knot 0 (P.weights 0)], [P.dBranch knot 1 (P.weights 1)],
      [P.tBranch knot (P.endpoints 0), P.tBranch knot (P.endpoints 1)]]⟩

def LowParameters.Admissible (P : LowParameters) : Prop :=
  (∀ j, P.theta j ∈ Set.Icc (0 : ℚ) 1) ∧ (∀ j, 0 ≤ P.weights j) ∧
    P.weights 0 ≤ 1 ∧ P.weights 1 ≤ 1 ∧
    (∀ j, P.point j ∈ Set.Icc (0 : ℚ) 1) ∧ 1 ≤ ∑ j, P.point j

instance (P : LowParameters) : Decidable P.Admissible := by
  unfold LowParameters.Admissible
  infer_instance

def LowParameters.check (P : LowParameters) (knot : ℕ) (R : Row) : Bool :=
  decide (P.Admissible ∧ knot < 2 ∧ rowSignature R = P.expectedSignature knot)

/-- Every successful correspondence check pays all original finite admissibility and exact fields. -/
theorem LowParameters.check_sound {P : LowParameters} {knot : ℕ} {R : Row}
    (h : P.check knot R = true) :
    P.Admissible ∧ knot < 2 ∧ rowSignature R = P.expectedSignature knot :=
  of_decide_eq_true h

end HlawkaSchatten.AboveExponent.Checks.MainLow
