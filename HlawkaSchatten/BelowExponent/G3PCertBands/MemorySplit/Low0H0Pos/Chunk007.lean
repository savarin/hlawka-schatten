/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk007

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).upperChild 3 (3/4)).lowerChild 3 (2)).lowerChild 3 (5/4)

def tree : CertTree :=
(.cut 2 (1/2)
          (.cut 2 (1/8)
            (.cone)
            (.row ⟨8409823756, 65259754745, .zero, (.variance 309737727641)⟩))
          (.row ⟨8409823756, 65259754745, .zero, (.variance 309737727641)⟩))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk007
