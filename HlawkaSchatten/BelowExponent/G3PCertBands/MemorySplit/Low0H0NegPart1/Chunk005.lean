/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk005

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).lowerChild 0 (9/34)).upperChild 2 (1/16)).lowerChild 1 (507/20000)

def tree : CertTree :=
(.cut 1 (521/40000)
          (.row ⟨8409823756, 34216307999, (.direct 30541785600 30794368929), (.chord .universal 3393555298 10180665226)⟩)
          (.cut 3 (0)
            (.cut 1 (307/16000)
              (.row ⟨34216307998, 41208676243, (.direct 0 21498342), (.chord .universal 3393555298 10180665226)⟩)
              (.row ⟨41208676242, 47103074780, (.direct 0 33594344), (.chord .universal 3393555298 10180665226)⟩))
            (.cut 1 (307/16000)
              (.row ⟨34216307998, 41208676243, (.direct 30541785600 30915201886), (.chord .universal 3393555298 10180665226)⟩)
              (.cut 3 (1/8)
                (.row ⟨41208676242, 47103074780, (.direct 10180561190 10567162020), (.chord .universal 3393555298 10180665226)⟩)
                (.row ⟨41208676242, 47103074780, (.direct 30541785600 31036965229), (.variance 651562574406)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk005
