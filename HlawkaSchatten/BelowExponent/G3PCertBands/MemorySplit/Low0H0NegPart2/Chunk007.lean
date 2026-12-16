/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk007

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart2Box).upperChild 2 (5/16)

def tree : CertTree :=
(.row ⟨8409823756, 65259754745, (.direct 30541785600 32536707074), (.chord .universal 43500686443 91625974997)⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk007
