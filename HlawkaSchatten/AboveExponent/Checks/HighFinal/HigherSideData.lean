/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherNodeCoverage

/-!
# Original side-comparison literal coefficient data

These are the original section6 six N values, six first coefficient
families and four second families. No new point, cell or calibration.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalPower

def sideNValues : List ℚ := [637/1000, 595/1000, 534/1000, 428/1000, 344/1000, 150/1000]

def sideNAt (row : Fin 6) : ℚ := sideNValues[row.val]'(by exact row.isLt)

structure SideCoefficients where
  a : ℚ
  b : ℚ
  c : ℚ
  D : ℚ
  A : ℚ
  B : ℚ

def sideCoefficientsAt (row : Fin 6) (second : Bool) : SideCoefficients :=
  let P := parameterAt row
  let N := sideNAt row
  let c := P.v / 2
  if second then ⟨P.k - 3 * N / 10 - P.L / 2, P.L / 2 + 2 * N / 5, c, P.D, 3/4, 7/25⟩
  else ⟨P.k - c - P.L / 2, P.L / 2, c, P.D,
    if row.val = 5 then 13/20 else 7/10, if row.val = 5 then 33/100 else 31/100⟩

abbrev SideCoefficientDomain (S : SideCoefficients) : Prop :=
  0 < S.a ∧ 0 ≤ S.c ∧ S.c < S.b ∧ 0 < S.D ∧ 0 ≤ S.A ∧ 0 ≤ S.B ∧
    64 * S.A ^ 3 ≤ 243 * (S.D * (S.b ^ 2 - S.c ^ 2) / (2 * S.a ^ 3)) ∧
    S.B ^ 2 ≤ S.D * S.b / S.a ^ 2 ∧ 1 < S.A + S.B + S.D / (2 * S.a)

def sideFamilies : List (Fin 6 × Bool) :=
  [(0,false), (1,false), (2,false), (3,false), (4,false), (5,false),
   (0,true), (1,true), (2,true), (3,true)]

def sideFamilyCheck (rs : Fin 6 × Bool) : Bool := decide (SideCoefficientDomain (sideCoefficientsAt rs.1 rs.2))

def sideRowCheck (row : Fin 6) : Bool :=
  let P := parameterAt row
  let N := sideNAt row
  let q := P.U - 1
  decide (0 < N ∧ P.v ≤ 4 * N / 5 ∧ (4 ≤ row.val → P.v ≤ 3 * N / 5)) &&
    rootFence (RatBounds.point 3) q.num.natAbs q.den 0 (2 * P.h / N)

-- All original ten coefficient families, in their original fixed roles.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_side_family_guards : sideFamilies.all sideFamilyCheck = true := by decide +kernel

-- Six exact N power bounds and the original clipping guards.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_side_row_guards : (List.finRange 6).all sideRowCheck = true := by decide +kernel

theorem side_family_count : sideFamilies.length = 10 := by decide +kernel

end HlawkaSchatten.AboveExponent.Checks.HighFinal
