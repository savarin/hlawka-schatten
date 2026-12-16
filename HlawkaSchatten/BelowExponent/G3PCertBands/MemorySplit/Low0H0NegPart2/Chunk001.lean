/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk001

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart2Box).lowerChild 2 (5/16)).upperChild 0 (9/34)).lowerChild 2 (7/32)).lowerChild 1 (507/20000)

def tree : CertTree :=
(.row ⟨8409823756, 47103074780, (.direct 30541785600 31534867434), (.chord .universal 10180665226 24716235638)⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk001
