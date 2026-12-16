/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk009

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).lowerChild 1 (507/20000)).lowerChild 2 (1/16)).lowerChild 1 (521/40000)).lowerChild 2 (1/32)).upperChild 1 (549/80000)

def tree : CertTree :=
(.cut 2 (1/64)
                (.cut 1 (1591/160000)
                  (.cut 3 (0)
                    (.row ⟨25156566545, 30058266442, (.direct 0 22587338), (.chord .universal 0 377061750)⟩)
                    (.cut 3 (1/8)
                      (.row ⟨25156566545, 30058266442, (.direct 10180561190 10481073168), (.chord .universal 0 377061750)⟩)
                      (.row ⟨25156566545, 30058266442, (.direct 30541785600 30927047828), (.variance 649845078982)⟩)))
                  (.cut 3 (0)
                    (.row ⟨30058266441, 34216307999, (.direct 0 34732248), (.chord .universal 0 377061750)⟩)
                    (.cut 3 (1/8)
                      (.row ⟨30058266441, 34216307999, (.direct 10180561190 10575428459), (.chord .universal 0 377061750)⟩)
                      (.row ⟨30058266441, 34216307999, (.direct 30541785600 31047509872), (.variance 649075109570)⟩))))
                (.cut 1 (1591/160000)
                  (.cut 3 (0)
                    (.row ⟨25156566545, 30058266442, (.direct 0 22587338), (.chord .universal 377061750 1131185174)⟩)
                    (.cut 3 (1/8)
                      (.cut 1 (2689/320000)
                        (.row ⟨25156566545, 27724992077, (.direct 10180561190 10434121772), (.chord .universal 377061750 1131185174)⟩)
                        (.row ⟨27724992076, 30058266442, (.direct 10180561190 10481073168), (.chord .universal 377061750 1131185174)⟩))
                      (.row ⟨25156566545, 30058266442, (.direct 30541785600 30927047828), (.variance 649845078982)⟩)))
                  (.cut 3 (0)
                    (.row ⟨30058266441, 34216307999, (.direct 0 34732248), (.chord .universal 377061750 1131185174)⟩)
                    (.cut 3 (1/8)
                      (.cut 3 (1/16)
                        (.row ⟨30058266441, 34216307999, (.direct 3393509060 3677779119), (.chord .universal 377061750 1131185174)⟩)
                        (.row ⟨30058266441, 34216307999, (.direct 10180561190 10575428459), (.variance 861695437641)⟩))
                      (.row ⟨30058266441, 34216307999, (.direct 30541785600 31047509872), (.variance 649075109570)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk009
