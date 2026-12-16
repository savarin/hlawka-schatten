/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk002

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).lowerChild 0 (9/34)).lowerChild 2 (1/16)).lowerChild 1 (507/20000)).lowerChild 2 (1/32)).upperChild 1 (521/40000)

def tree : CertTree :=
(.cut 1 (307/16000)
              (.cut 1 (2577/160000)
                (.cut 2 (1/64)
                  (.cut 3 (0)
                    (.row ⟨34216307998, 37887606004, (.direct 0 16249498), (.chord .universal 0 377061750)⟩)
                    (.row ⟨34216307998, 37887606004, (.direct 30541785600 30854669742), (.chord .universal 0 377061750)⟩))
                  (.cut 3 (0)
                    (.row ⟨34216307998, 37887606004, (.direct 0 16249498), (.chord .universal 377061750 1131185174)⟩)
                    (.cut 3 (1/8)
                      (.row ⟨34216307998, 37887606004, (.direct 10180561190 10424466220), (.chord .universal 377061750 1131185174)⟩)
                      (.row ⟨34216307998, 37887606004, (.direct 30541785600 30854669742), (.variance 651562574406)⟩))))
                (.cut 3 (0)
                  (.row ⟨37887606003, 41208676243, (.direct 0 21498342), (.chord .universal 0 1131185174)⟩)
                  (.cut 3 (1/8)
                    (.row ⟨37887606003, 41208676243, (.direct 10180561190 10471804058), (.chord .universal 0 1131185174)⟩)
                    (.row ⟨37887606003, 41208676243, (.direct 30541785600 30915201886), (.variance 651562574406)⟩))))
              (.cut 3 (0)
                (.row ⟨41208676242, 47103074780, (.direct 0 33594344), (.chord .universal 0 1131185174)⟩)
                (.cut 3 (1/8)
                  (.cut 3 (1/16)
                    (.row ⟨41208676242, 47103074780, (.direct 3393509060 3671782361), (.chord .universal 0 1131185174)⟩)
                    (.row ⟨41208676242, 47103074780, (.direct 10180561190 10567162020), (.variance 868750156237)⟩))
                  (.row ⟨41208676242, 47103074780, (.direct 30541785600 31036965229), (.variance 651562574406)⟩))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk002
