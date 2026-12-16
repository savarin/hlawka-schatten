/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk003

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).lowerChild 0 (9/34)).lowerChild 2 (1/16)).lowerChild 1 (507/20000)).upperChild 2 (1/32)

def tree : CertTree :=
(.cut 1 (521/40000)
            (.cut 1 (549/80000)
              (.row ⟨8409823756, 25156566546, (.direct 30541785600 30674456287), (.chord .universal 1131185174 3393555298)⟩)
              (.cut 1 (1591/160000)
                (.row ⟨25156566545, 30058266442, (.direct 30541785600 30734298193), (.chord .universal 1131185174 3393555298)⟩)
                (.cut 3 (0)
                  (.row ⟨30058266441, 34216307999, (.direct 0 11577417), (.chord .universal 1131185174 3393555298)⟩)
                  (.row ⟨30058266441, 34216307999, (.direct 30541785600 30794368929), (.chord .universal 1131185174 3393555298)⟩))))
            (.cut 1 (307/16000)
              (.cut 3 (0)
                (.row ⟨34216307998, 41208676243, (.direct 0 21498342), (.chord .universal 1131185174 3393555298)⟩)
                (.cut 3 (1/8)
                  (.cut 1 (2577/160000)
                    (.row ⟨34216307998, 37887606004, (.direct 10180561190 10424466220), (.chord .universal 1131185174 3393555298)⟩)
                    (.row ⟨37887606003, 41208676243, (.direct 10180561190 10471804058), (.chord .universal 1131185174 3393555298)⟩))
                  (.row ⟨34216307998, 41208676243, (.direct 30541785600 30915201886), (.variance 651562574406)⟩)))
              (.cut 3 (0)
                (.row ⟨41208676242, 47103074780, (.direct 0 33594344), (.chord .universal 1131185174 3393555298)⟩)
                (.cut 3 (1/8)
                  (.cut 1 (3563/160000)
                    (.cut 3 (1/16)
                      (.row ⟨41208676242, 44262285822, (.direct 3393509060 3637148568), (.chord .universal 1131185174 3393555298)⟩)
                      (.row ⟨41208676242, 44262285822, (.direct 10180561190 10519368878), (.variance 868750156237)⟩))
                    (.cut 3 (1/16)
                      (.row ⟨44262285821, 47103074780, (.direct 3393509060 3671782361), (.chord .universal 1131185174 3393555298)⟩)
                      (.row ⟨44262285821, 47103074780, (.direct 10180561190 10567162020), (.variance 868750156237)⟩)))
                  (.row ⟨41208676242, 47103074780, (.direct 30541785600 31036965229), (.variance 651562574406)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk003
