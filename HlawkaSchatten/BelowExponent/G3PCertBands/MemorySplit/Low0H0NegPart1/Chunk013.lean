/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk013

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).lowerChild 1 (507/20000)).upperChild 2 (1/16)

def tree : CertTree :=
(.cut 1 (521/40000)
          (.row ⟨8409823756, 34216307999, (.direct 30541785600 31047509872), (.chord .universal 3393555298 10180665226)⟩)
          (.cut 3 (0)
            (.cut 1 (307/16000)
              (.row ⟨34216307998, 41208676243, (.direct 0 64495020), (.chord .universal 3393555298 10180665226)⟩)
              (.cut 1 (3563/160000)
                (.row ⟨41208676242, 44262285822, (.direct 0 81867039), (.chord .universal 3393555298 10180665226)⟩)
                (.row ⟨44262285821, 47103074780, (.direct 0 100783024), (.chord .universal 3393555298 10180665226)⟩)))
            (.cut 1 (307/16000)
              (.cut 3 (1/8)
                (.cut 1 (2577/160000)
                  (.row ⟨34216307998, 37887606004, (.direct 10180561190 10670390027), (.chord .universal 3393555298 10180665226)⟩)
                  (.row ⟨37887606003, 41208676243, (.direct 10180561190 10765961427), (.chord .universal 3393555298 10180665226)⟩))
                (.row ⟨34216307998, 41208676243, (.direct 30541785600 31290080361), (.variance 648305868116)⟩))
              (.cut 3 (1/8)
                (.cut 1 (3563/160000)
                  (.cut 3 (1/16)
                    (.row ⟨41208676242, 44262285822, (.direct 3393509060 3886918077), (.chord .universal 3393555298 10180665226)⟩)
                    (.row ⟨41208676242, 44262285822, (.direct 10180561190 10862146243), (.variance 855248275662)⟩))
                  (.cut 3 (1/16)
                    (.cut 0 (27/68)
                      (.row ⟨44262285821, 47103074780, (.direct 3393509060 3813909244), (.chord .universal 3393555298 10180665226)⟩)
                      (.row ⟨44262285821, 47103074780, (.direct 3393509060 3958018379), (.chord .universal 3393555298 10180665226)⟩))
                    (.row ⟨44262285821, 47103074780, (.direct 10180561190 10958948089), (.variance 853122354702)⟩)))
                (.row ⟨41208676242, 47103074780, (.direct 30541785600 31534867434), (.variance 646769554587)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk013
