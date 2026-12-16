/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk011

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).lowerChild 1 (507/20000)).lowerChild 2 (1/16)).upperChild 1 (521/40000)).lowerChild 2 (1/32)

def tree : CertTree :=
(.cut 1 (307/16000)
              (.cut 1 (2577/160000)
                (.cut 2 (1/64)
                  (.cut 3 (0)
                    (.row ⟨34216307998, 37887606004, (.direct 0 48748488), (.chord .universal 0 377061750)⟩)
                    (.row ⟨34216307998, 37887606004, (.direct 30541785600 31168519653), (.chord .universal 0 377061750)⟩))
                  (.cut 3 (0)
                    (.row ⟨34216307998, 37887606004, (.direct 0 48748488), (.chord .universal 377061750 1131185174)⟩)
                    (.cut 3 (1/8)
                      (.cut 3 (1/16)
                        (.row ⟨34216307998, 37887606004, (.direct 3393509060 3746801612), (.chord .universal 377061750 1131185174)⟩)
                        (.row ⟨34216307998, 37887606004, (.direct 10180561190 10670390027), (.variance 859534690642)⟩))
                      (.row ⟨34216307998, 37887606004, (.direct 30541785600 31168519653), (.variance 648305868116)⟩))))
                (.cut 3 (0)
                  (.row ⟨37887606003, 41208676243, (.direct 0 64495020), (.chord .universal 0 1131185174)⟩)
                  (.cut 3 (1/8)
                    (.cut 3 (1/16)
                      (.row ⟨37887606003, 41208676243, (.direct 3393509060 3816513550), (.chord .universal 0 1131185174)⟩)
                      (.row ⟨37887606003, 41208676243, (.direct 10180561190 10765961427), (.variance 857385679130)⟩))
                    (.row ⟨37887606003, 41208676243, (.direct 30541785600 31290080361), (.variance 647537350994)⟩))))
              (.cut 1 (3563/160000)
                (.cut 3 (0)
                  (.row ⟨41208676242, 44262285822, (.direct 0 81867039), (.chord .universal 0 1131185174)⟩)
                  (.cut 3 (1/8)
                    (.row ⟨41208676242, 44262285822, (.direct 10180561190 10862146243), (.chord .universal 0 1131185174)⟩)
                    (.row ⟨41208676242, 44262285822, (.direct 30541785600 31412195210), (.variance 646769554587)⟩)))
                (.cut 3 (0)
                  (.row ⟨44262285821, 47103074780, (.direct 0 100783024), (.chord .universal 0 1131185174)⟩)
                  (.cut 3 (1/8)
                    (.row ⟨44262285821, 47103074780, (.direct 10180561190 10958948089), (.chord .universal 0 1131185174)⟩)
                    (.row ⟨44262285821, 47103074780, (.direct 30541785600 31534867434), (.variance 646002475287)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk011
