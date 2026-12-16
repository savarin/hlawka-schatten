/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk023

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).upperChild 1 (507/20000)).upperChild 2 (1/16)).upperChild 3 (0)).upperChild 1 (1507/40000)).lowerChild 3 (1/8)).upperChild 1 (3507/80000)).upperChild 3 (1/16)

def tree : CertTree :=
(.cut 0 (27/68)
                    (.row ⟨61266886282, 65259754745, (.direct 10180561190 11354366524), (.variance 838552256716)⟩)
                    (.row ⟨61266886282, 65259754745, (.direct 10180561190 11756018906), (.variance 824731393798)⟩))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk023
