/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk001

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).lowerChild 0 (9/34)).lowerChild 2 (1/16)).lowerChild 1 (507/20000)).lowerChild 2 (1/32)).lowerChild 1 (521/40000)).upperChild 1 (549/80000)

def tree : CertTree :=
(.cut 2 (1/64)
                (.cut 1 (1591/160000)
                  (.cut 3 (0)
                    (.row ⟨25156566545, 30058266442, (.direct 0 7529114), (.chord .universal 0 377061750)⟩)
                    (.cut 3 (1/8)
                      (.row ⟨25156566545, 30058266442, (.direct 10180561190 10330466177), (.chord .universal 0 377061750)⟩)
                      (.row ⟨25156566545, 30058266442, (.direct 30541785600 30734298193), (.variance 651562574406)⟩)))
                  (.cut 3 (0)
                    (.row ⟨30058266441, 34216307999, (.direct 0 11577417), (.chord .universal 0 377061750)⟩)
                    (.cut 3 (1/8)
                      (.row ⟨30058266441, 34216307999, (.direct 10180561190 10377354033), (.chord .universal 0 377061750)⟩)
                      (.row ⟨30058266441, 34216307999, (.direct 30541785600 30794368929), (.variance 651562574406)⟩))))
                (.cut 1 (1591/160000)
                  (.cut 3 (0)
                    (.row ⟨25156566545, 30058266442, (.direct 0 7529114), (.chord .universal 377061750 1131185174)⟩)
                    (.cut 3 (1/8)
                      (.row ⟨25156566545, 30058266442, (.direct 10180561190 10330466177), (.chord .universal 377061750 1131185174)⟩)
                      (.row ⟨25156566545, 30058266442, (.direct 30541785600 30734298193), (.variance 651562574406)⟩)))
                  (.cut 3 (0)
                    (.row ⟨30058266441, 34216307999, (.direct 0 11577417), (.chord .universal 377061750 1131185174)⟩)
                    (.cut 3 (1/8)
                      (.row ⟨30058266441, 34216307999, (.direct 10180561190 10377354033), (.chord .universal 377061750 1131185174)⟩)
                      (.row ⟨30058266441, 34216307999, (.direct 30541785600 30794368929), (.variance 651562574406)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk001
