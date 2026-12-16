/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk002

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart2Box).lowerChild 2 (5/16)).upperChild 0 (9/34)).lowerChild 2 (7/32)).upperChild 1 (507/20000)).lowerChild 3 (0)).lowerChild 1 (1507/40000)

def tree : CertTree :=
(.cut 1 (2521/80000)
                (.row ⟨47103074779, 52289153047, (.direct 0 142996572), (.chord .universal 10180665226 24716235638)⟩)
                (.cut 0 (27/68)
                  (.row ⟨52289153046, 56969892572, (.direct 0 120894594), (.chord .universal 10180665226 24716235638)⟩)
                  (.cut 1 (1107/32000)
                    (.row ⟨52289153046, 54683802193, (.direct 0 166195144), (.chord .universal 10180665226 24716235638)⟩)
                    (.row ⟨54683802192, 56969892572, (.direct 0 190734862), (.chord .universal 10180665226 24716235638)⟩))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk002
