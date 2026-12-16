/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3HeadDataCore
public import Mathlib.Tactic.FinCases
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J00
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J01
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J02
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J03
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J04
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J05
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J06
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J07
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J08
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J09
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J10
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U0J11
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J00
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J01
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J02
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J03
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J04
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J05
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J06
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J07
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J08
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J09
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J10
public import HlawkaSchatten.BelowExponent.G3HeadDepths.MemorySplit.Band0.U1J11

/-! Exhaustive finite assembly of every original Boolean/index case. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false

public section

namespace HlawkaSchatten.BelowExponent
open G3HeadData

theorem headCornerChecksBand0 : ∀ upper j, headPairOK 0 upper j := by
  intro upper j
  cases upper <;> fin_cases j
  · exact G3HeadData.MemorySplit.Band0.U0J00.checked
  · exact G3HeadData.MemorySplit.Band0.U0J01.checked
  · exact G3HeadData.MemorySplit.Band0.U0J02.checked
  · exact G3HeadData.MemorySplit.Band0.U0J03.checked
  · exact G3HeadData.MemorySplit.Band0.U0J04.checked
  · exact G3HeadData.MemorySplit.Band0.U0J05.checked
  · exact G3HeadData.MemorySplit.Band0.U0J06.checked
  · exact G3HeadData.MemorySplit.Band0.U0J07.checked
  · exact G3HeadData.MemorySplit.Band0.U0J08.checked
  · exact G3HeadData.MemorySplit.Band0.U0J09.checked
  · exact G3HeadData.MemorySplit.Band0.U0J10.checked
  · exact G3HeadData.MemorySplit.Band0.U0J11.checked
  · exact G3HeadData.MemorySplit.Band0.U1J00.checked
  · exact G3HeadData.MemorySplit.Band0.U1J01.checked
  · exact G3HeadData.MemorySplit.Band0.U1J02.checked
  · exact G3HeadData.MemorySplit.Band0.U1J03.checked
  · exact G3HeadData.MemorySplit.Band0.U1J04.checked
  · exact G3HeadData.MemorySplit.Band0.U1J05.checked
  · exact G3HeadData.MemorySplit.Band0.U1J06.checked
  · exact G3HeadData.MemorySplit.Band0.U1J07.checked
  · exact G3HeadData.MemorySplit.Band0.U1J08.checked
  · exact G3HeadData.MemorySplit.Band0.U1J09.checked
  · exact G3HeadData.MemorySplit.Band0.U1J10.checked
  · exact G3HeadData.MemorySplit.Band0.U1J11.checked

end HlawkaSchatten.BelowExponent
