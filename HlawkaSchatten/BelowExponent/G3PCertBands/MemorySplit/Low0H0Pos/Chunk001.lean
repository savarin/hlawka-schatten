/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk001

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).lowerChild 3 (3/4)).upperChild 3 (-1/4)).lowerChild 3 (1/4)).lowerChild 2 (1/2)).lowerChild 2 (1/8)).lowerChild 2 (1/16)).lowerChild 1 (507/20000)

def tree : CertTree :=
(.cut 2 (1/32)
                  (.cut 1 (521/40000)
                    (.cut 2 (1/64)
                      (.cut 1 (549/80000)
                        (.cut 2 (1/128)
                          (.cut 1 (121/32000)
                            (.cut 2 (1/256)
                              (.cut 3 (0)
                                (.row ⟨8409823756, 18897520425, (.direct 0 4854982), (.chord .universal 0 41895756)⟩)
                                (.cut 1 (717/320000)
                                  (.cut 2 (1/512)
                                    (.row ⟨8409823756, 14699990036, (.direct 30541785600 30628268348), (.chord .universal 0 13965253)⟩)
                                    (.row ⟨8409823756, 14699990036, (.direct 30541785600 30628268348), (.chord .universal 13965253 41895756)⟩))
                                  (.row ⟨14699990035, 18897520425, (.direct 30541785600 30687754311), (.chord .universal 0 41895756)⟩)))
                              (.cut 3 (0)
                                (.row ⟨8409823756, 18897520425, (.direct 0 4854982), (.chord .universal 41895756 125687259)⟩)
                                (.cut 1 (717/320000)
                                  (.row ⟨8409823756, 14699990036, (.direct 30541785600 30628268348), (.chord .universal 41895756 125687259)⟩)
                                  (.row ⟨14699990035, 18897520425, (.direct 30541785600 30687754311), (.chord .universal 41895756 125687259)⟩))))
                            (.row ⟨18897520424, 25156566546, (.direct 30541785600 30807130356), (.chord .universal 0 125687259)⟩))
                          (.cut 1 (121/32000)
                            (.row ⟨8409823756, 18897520425, (.direct 30541785600 30687754311), (.chord .universal 125687259 377061750)⟩)
                            (.row ⟨18897520424, 25156566546, (.direct 30541785600 30807130356), (.chord .universal 125687259 377061750)⟩)))
                        (.cut 1 (1591/160000)
                          (.row ⟨25156566545, 30058266442, (.direct 30541785600 30927047828), (.chord .universal 0 377061750)⟩)
                          (.row ⟨30058266441, 34216307999, (.direct 30541785600 31047509872), (.chord .universal 0 377061750)⟩)))
                      (.cut 1 (549/80000)
                        (.row ⟨8409823756, 25156566546, (.direct 30541785600 30807130356), (.chord .universal 377061750 1131185174)⟩)
                        (.cut 1 (1591/160000)
                          (.row ⟨25156566545, 30058266442, (.direct 30541785600 30927047828), (.chord .universal 377061750 1131185174)⟩)
                          (.row ⟨30058266441, 34216307999, (.direct 30541785600 31047509872), (.chord .universal 377061750 1131185174)⟩))))
                    (.cut 1 (307/16000)
                      (.cut 2 (1/64)
                        (.row ⟨34216307998, 41208676243, (.direct 30541785600 31290080361), (.chord .universal 0 377061750)⟩)
                        (.row ⟨34216307998, 41208676243, (.direct 30541785600 31290080361), (.chord .universal 377061750 1131185174)⟩))
                      (.cut 2 (1/64)
                        (.row ⟨41208676242, 47103074780, (.direct 30541785600 31534867434), (.chord .universal 0 377061750)⟩)
                        (.row ⟨41208676242, 47103074780, (.direct 30541785600 31534867434), (.chord .universal 377061750 1131185174)⟩))))
                  (.cut 1 (521/40000)
                    (.cut 1 (549/80000)
                      (.row ⟨8409823756, 25156566546, (.direct 30541785600 30807130356), (.chord .universal 1131185174 3393555298)⟩)
                      (.row ⟨25156566545, 34216307999, (.direct 30541785600 31047509872), (.chord .universal 1131185174 3393555298)⟩))
                    (.cut 1 (307/16000)
                      (.row ⟨34216307998, 41208676243, (.direct 30541785600 31290080361), (.chord .universal 1131185174 3393555298)⟩)
                      (.cut 1 (3563/160000)
                        (.row ⟨41208676242, 44262285822, (.direct 30541785600 31412195210), (.chord .universal 1131185174 3393555298)⟩)
                        (.row ⟨44262285821, 47103074780, (.direct 30541785600 31534867434), (.chord .universal 1131185174 3393555298)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk001
