/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Tactic.FinCases

public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
public import HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

/-!
# Exact original LOW payloads

Every original vertex and both closed knots select their already checked
literal rows. Only existing proof terms are reused, not numerical tests.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support

/-- Complete typed original cell payload, with no missing vertex, knot or default row. -/
structure LowCellPayload where
  vertexCount : ℕ
  parameters : Fin vertexCount → LowParameters
  rows : Fin vertexCount → Fin 2 → Row
  theta : Fin 3 → ℚ
  kind : ProjectionKind
  bindings : ∀ v k, (parameters v).check k.val (rows v k) = true
  rowChecks : ∀ v k, (rows v k).check = true
  sameTheta : ∀ v, (parameters v).theta = theta
  sameKind : ∀ v, (parameters v).kind = kind

/-- Original cell 0: every one of its 8 vertices and both literal knots. -/
def lowCellPayload000 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow2.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow3.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow4.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow5.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow6.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow7.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow8.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow9.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow10.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow11.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow12.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow13.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow14.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow15.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow16.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked1
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked2
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked3
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked4
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked5
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked6
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked7
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked8
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked9
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked10
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked11
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked12
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked13
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked14
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked15
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked16
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow2.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow3.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow4.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow5.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow6.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow7.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow8.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow9.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow10.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow11.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow12.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow13.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow14.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow15.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow16.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 1: every one of its 10 vertices and both literal knots. -/
def lowCellPayload001 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow17.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow18.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow19.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow20.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow21.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow22.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow23.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow24.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow25.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow26.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow27.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow28.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow29.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow30.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow31.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow32.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow33.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow34.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow35.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow36.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked17
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked18
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked19
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked20
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked21
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked22
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked23
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked24
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked25
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked26
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked27
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked28
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked29
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked30
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked31
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked32
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked33
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked34
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked35
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked36
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow17.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow18.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow19.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow20.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow21.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow22.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow23.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow24.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow25.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow26.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow27.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow28.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow29.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow30.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow31.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow32.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow33.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow34.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow35.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow36.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 2: every one of its 8 vertices and both literal knots. -/
def lowCellPayload002 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow37.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow38.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow39.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow40.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow42.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow43.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow44.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow45.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow46.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow47.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow48.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow49.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow50.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow51.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow52.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked37
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked38
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked39
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked40
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked41
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked42
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked43
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked44
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked45
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked46
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked47
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked48
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked49
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked50
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked51
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked52
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow37.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow38.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow39.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow40.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow42.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow43.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow44.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow45.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow46.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow47.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow48.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow49.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow50.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow51.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow52.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 3: every one of its 6 vertices and both literal knots. -/
def lowCellPayload003 : LowCellPayload where
  vertexCount := 6
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params5]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow53.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow54.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow55.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow56.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow57.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow58.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow59.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow60.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow61.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow62.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow63.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow64.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked53
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked54
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked55
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked56
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked57
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked58
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked59
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked60
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked61
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked62
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked63
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked64
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow53.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow54.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow55.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow56.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow57.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow58.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow59.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow60.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow61.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow62.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow63.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow64.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 4: every one of its 10 vertices and both literal knots. -/
def lowCellPayload004 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow65.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow66.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow67.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow68.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow69.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow70.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow71.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow72.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow73.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow74.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow75.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow76.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow77.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow78.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow79.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow80.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow81.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow82.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow83.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow84.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked65
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked66
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked67
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked68
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked69
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked70
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked71
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked72
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked73
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked74
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked75
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked76
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked77
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked78
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked79
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked80
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked81
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked82
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked83
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked84
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow65.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow66.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow67.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow68.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow69.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow70.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow71.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow72.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow73.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow74.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow75.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow76.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow77.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow78.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow79.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow80.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow81.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow82.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow83.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow84.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 5: every one of its 8 vertices and both literal knots. -/
def lowCellPayload005 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow85.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow86.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow87.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow88.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow89.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow90.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow91.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow92.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow93.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow94.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow95.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow96.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow97.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow98.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow99.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow100.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked85
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked86
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked87
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked88
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked89
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked90
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked91
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked92
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked93
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked94
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked95
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked96
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked97
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked98
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked99
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked100
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow85.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow86.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow87.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow88.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow89.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow90.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow91.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow92.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow93.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow94.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow95.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow96.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow97.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow98.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow99.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow100.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 6: every one of its 8 vertices and both literal knots. -/
def lowCellPayload006 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow101.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow102.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow103.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow104.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow105.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow106.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow107.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow108.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow109.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow110.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow111.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow112.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow113.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow114.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow115.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow116.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked101
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked102
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked103
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked104
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked105
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked106
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked107
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked108
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked109
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked110
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked111
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked112
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked113
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked114
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked115
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked116
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow101.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow102.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow103.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow104.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow105.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow106.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow107.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow108.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow109.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow110.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow111.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow112.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow113.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow114.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow115.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow116.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 7: every one of its 8 vertices and both literal knots. -/
def lowCellPayload007 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow117.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow118.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow119.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow120.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow121.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow122.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow123.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow124.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow125.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow126.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow127.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow128.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow129.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow130.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow131.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow132.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked117
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked118
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked119
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked120
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked121
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked122
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked123
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked124
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked125
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked126
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked127
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked128
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked129
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked130
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked131
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked132
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow117.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow118.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow119.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow120.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow121.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow122.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow123.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow124.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow125.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow126.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow127.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow128.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow129.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow130.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow131.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow132.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 8: every one of its 8 vertices and both literal knots. -/
def lowCellPayload008 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow133.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow134.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow135.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow136.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow137.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow138.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow139.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow140.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow141.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow142.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow143.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow144.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow145.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow146.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow147.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow148.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.theta
  kind := .high
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked133
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked134
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked135
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked136
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked137
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked138
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked139
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked140
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked141
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked142
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked143
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked144
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked145
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked146
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked147
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked148
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow133.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow134.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow135.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow136.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow137.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow138.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow139.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow140.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow141.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow142.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow143.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow144.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow145.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow146.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow147.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow148.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 9: every one of its 12 vertices and both literal knots. -/
def lowCellPayload009 : LowCellPayload where
  vertexCount := 12
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params9, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params10, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params11]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow149.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow150.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow151.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow152.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow153.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow154.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow155.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow156.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow157.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow158.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow159.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow160.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow161.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow162.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow163.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow164.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow165.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow166.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow167.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow168.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow169.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow170.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow171.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow172.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.theta
  kind := .high
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked149
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked150
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked151
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked152
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked153
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked154
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked155
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked156
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked157
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked158
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked159
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked160
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked161
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked162
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked163
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked164
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked165
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked166
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked167
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked168
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked169
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked170
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked171
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked172
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow149.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow150.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow151.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow152.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow153.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow154.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow155.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow156.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow157.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow158.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow159.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow160.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow161.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow162.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow163.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow164.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow165.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow166.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow167.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow168.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow169.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow170.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow171.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow172.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 10: every one of its 10 vertices and both literal knots. -/
def lowCellPayload010 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow173.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow174.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow175.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow176.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow177.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow178.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow179.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow180.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow181.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow182.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow183.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow184.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow185.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow186.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow187.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow188.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow189.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow190.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow191.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow192.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.theta
  kind := .high
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked173
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked174
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked175
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked176
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked177
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked178
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked179
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked180
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked181
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked182
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked183
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked184
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked185
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked186
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked187
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked188
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked189
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked190
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked191
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked192
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow173.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow174.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow175.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow176.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow177.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow178.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow179.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow180.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow181.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow182.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow183.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow184.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow185.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow186.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow187.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow188.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow189.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow190.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow191.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow192.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 11: every one of its 10 vertices and both literal knots. -/
def lowCellPayload011 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow193.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow194.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow195.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow196.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow197.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow198.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow199.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow200.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow201.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow202.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow203.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow204.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow205.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow206.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow207.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow208.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow209.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow210.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow211.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow212.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.theta
  kind := .high
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked193
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked194
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked195
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked196
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked197
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked198
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked199
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked200
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked201
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked202
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked203
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked204
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked205
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked206
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked207
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked208
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked209
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked210
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked211
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked212
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow193.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow194.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow195.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow196.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow197.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow198.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow199.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow200.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow201.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow202.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow203.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow204.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow205.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow206.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow207.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow208.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow209.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow210.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow211.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow212.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 12: every one of its 6 vertices and both literal knots. -/
def lowCellPayload012 : LowCellPayload where
  vertexCount := 6
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params5]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow213.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow214.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow215.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow216.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow217.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow218.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow219.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow220.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow221.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow222.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow223.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow224.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.theta
  kind := .high
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked213
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked214
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked215
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked216
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked217
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked218
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked219
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked220
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked221
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked222
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked223
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked224
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow213.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow214.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow215.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow216.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow217.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow218.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow219.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow220.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow221.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow222.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow223.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow224.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 13: every one of its 8 vertices and both literal knots. -/
def lowCellPayload013 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow225.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow226.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow227.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow228.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow229.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow230.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow231.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow232.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow233.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow234.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow235.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow236.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow237.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow238.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow239.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow240.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked225
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked226
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked227
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked228
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked229
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked230
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked231
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked232
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked233
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked234
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked235
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked236
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked237
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked238
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked239
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked240
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow225.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow226.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow227.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow228.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow229.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow230.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow231.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow232.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow233.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow234.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow235.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow236.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow237.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow238.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow239.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow240.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 14: every one of its 10 vertices and both literal knots. -/
def lowCellPayload014 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow241.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow242.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow243.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow244.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow245.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow246.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow247.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow248.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow249.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow250.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow251.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow252.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow253.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow254.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow255.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow256.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow257.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow258.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow259.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow260.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked241
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked242
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked243
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked244
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked245
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked246
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked247
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked248
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked249
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked250
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked251
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked252
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked253
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked254
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked255
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked256
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked257
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked258
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked259
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked260
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow241.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow242.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow243.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow244.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow245.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow246.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow247.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow248.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow249.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow250.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow251.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow252.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow253.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow254.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow255.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow256.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow257.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow258.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow259.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow260.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 15: every one of its 10 vertices and both literal knots. -/
def lowCellPayload015 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow261.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow262.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow263.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow264.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow265.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow266.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow267.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow268.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow269.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow270.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow271.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow272.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow273.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow274.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow275.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow276.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow277.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow278.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow279.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow280.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked261
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked262
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked263
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked264
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked265
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked266
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked267
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked268
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked269
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked270
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked271
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked272
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked273
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked274
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked275
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked276
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked277
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked278
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked279
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked280
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow261.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow262.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow263.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow264.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow265.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow266.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow267.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow268.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow269.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow270.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow271.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow272.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow273.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow274.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow275.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow276.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow277.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow278.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow279.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow280.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 16: every one of its 8 vertices and both literal knots. -/
def lowCellPayload016 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow281.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow282.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow283.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow284.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow285.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow286.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow287.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow288.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow289.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow290.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow291.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow292.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow293.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow294.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow295.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow296.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked281
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked282
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked283
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked284
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked285
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked286
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked287
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked288
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked289
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked290
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked291
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked292
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked293
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked294
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked295
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked296
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow281.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow282.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow283.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow284.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow285.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow286.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow287.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow288.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow289.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow290.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow291.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow292.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow293.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow294.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow295.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow296.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 17: every one of its 8 vertices and both literal knots. -/
def lowCellPayload017 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow297.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow298.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow299.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow300.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow301.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow302.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow303.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow304.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow305.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow306.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow307.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow308.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow309.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow310.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow311.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow312.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked297
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked298
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked299
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked300
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked301
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked302
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked303
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked304
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked305
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked306
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked307
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked308
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked309
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked310
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked311
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked312
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow297.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow298.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow299.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow300.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow301.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow302.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow303.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow304.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow305.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow306.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow307.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow308.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow309.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow310.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow311.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow312.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 18: every one of its 6 vertices and both literal knots. -/
def lowCellPayload018 : LowCellPayload where
  vertexCount := 6
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params5]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow313.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow314.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow315.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow316.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow317.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow318.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow319.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow320.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow321.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow322.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow323.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow324.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked313
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked314
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked315
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked316
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked317
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked318
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked319
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked320
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked321
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked322
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked323
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked324
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow313.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow314.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow315.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow316.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow317.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow318.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow319.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow320.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow321.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow322.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow323.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow324.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 19: every one of its 10 vertices and both literal knots. -/
def lowCellPayload019 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow325.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow326.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow327.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow328.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow329.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow330.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow331.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow332.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow333.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow334.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow335.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow336.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow337.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow338.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow339.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow340.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow341.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow342.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow343.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow344.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked325
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked326
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked327
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked328
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked329
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked330
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked331
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked332
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked333
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked334
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked335
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked336
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked337
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked338
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked339
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked340
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked341
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked342
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked343
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked344
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow325.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow326.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow327.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow328.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow329.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow330.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow331.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow332.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow333.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow334.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow335.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow336.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow337.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow338.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow339.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow340.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow341.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow342.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow343.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow344.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- Original cell 20: every one of its 8 vertices and both literal knots. -/
def lowCellPayload020 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow345.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow346.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow347.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow348.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow349.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow350.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow351.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow352.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow353.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow354.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow355.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow356.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow357.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow358.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow359.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow360.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked345
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked346
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked347
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked348
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked349
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked350
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked351
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked352
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked353
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked354
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked355
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked356
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked357
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked358
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked359
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked360
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow345.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow346.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow347.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow348.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow349.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow350.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow351.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow352.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow353.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow354.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow355.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow356.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow357.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow358.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow359.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow360.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl

/-- All original21 cells have a finite index; no default cell or dropped boundary. -/
def lowCellPayloads : Fin 21 → LowCellPayload :=
  ![lowCellPayload000, lowCellPayload001, lowCellPayload002, lowCellPayload003, lowCellPayload004, lowCellPayload005, lowCellPayload006, lowCellPayload007, lowCellPayload008, lowCellPayload009, lowCellPayload010, lowCellPayload011, lowCellPayload012, lowCellPayload013, lowCellPayload014, lowCellPayload015, lowCellPayload016, lowCellPayload017, lowCellPayload018, lowCellPayload019, lowCellPayload020]

end HlawkaSchatten.AboveExponent.Checks.MainLow
