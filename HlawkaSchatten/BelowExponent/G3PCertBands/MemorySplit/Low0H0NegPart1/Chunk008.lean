/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk008

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).lowerChild 1 (507/20000)).lowerChild 2 (1/16)).lowerChild 1 (521/40000)).lowerChild 2 (1/32)).lowerChild 1 (549/80000)

def tree : CertTree :=
(.cut 2 (1/64)
                (.cut 1 (121/32000)
                  (.cut 2 (1/128)
                    (.cut 2 (1/256)
                      (.cut 3 (0)
                        (.cut 1 (717/320000)
                          (.row ⟨8409823756, 14699990036, (.direct 0 2115672), (.chord .universal 0 41895756)⟩)
                          (.row ⟨14699990035, 18897520425, (.direct 0 4854982), (.chord .universal 0 41895756)⟩))
                        (.cut 1 (717/320000)
                          (.cut 3 (1/8)
                            (.cut 1 (941/640000)
                              (.row ⟨8409823756, 12008713038, (.direct 10180561190 10224693518), (.chord .universal 0 41895756)⟩)
                              (.row ⟨12008713037, 14699990036, (.direct 10180561190 10247814308), (.chord .universal 0 41895756)⟩))
                            (.row ⟨8409823756, 14699990036, (.direct 30541785600 30628268348), (.variance 651387216243)⟩))
                          (.row ⟨14699990035, 18897520425, (.direct 30541785600 30687754311), (.chord .universal 0 41895756)⟩)))
                      (.cut 3 (0)
                        (.cut 1 (717/320000)
                          (.row ⟨8409823756, 14699990036, (.direct 0 2115672), (.chord .universal 41895756 125687259)⟩)
                          (.row ⟨14699990035, 18897520425, (.direct 0 4854982), (.chord .universal 41895756 125687259)⟩))
                        (.cut 1 (717/320000)
                          (.cut 3 (1/8)
                            (.row ⟨8409823756, 14699990036, (.direct 10180561190 10247814308), (.chord .universal 41895756 125687259)⟩)
                            (.row ⟨8409823756, 14699990036, (.direct 30541785600 30628268348), (.variance 651387216243)⟩))
                          (.row ⟨14699990035, 18897520425, (.direct 30541785600 30687754311), (.chord .universal 41895756 125687259)⟩))))
                    (.cut 3 (0)
                      (.cut 1 (717/320000)
                        (.row ⟨8409823756, 14699990036, (.direct 0 2115672), (.chord .universal 125687259 377061750)⟩)
                        (.row ⟨14699990035, 18897520425, (.direct 0 4854982), (.chord .universal 125687259 377061750)⟩))
                      (.cut 1 (717/320000)
                        (.row ⟨8409823756, 14699990036, (.direct 30541785600 30628268348), (.chord .universal 125687259 377061750)⟩)
                        (.row ⟨14699990035, 18897520425, (.direct 30541785600 30687754311), (.chord .universal 125687259 377061750)⟩))))
                  (.cut 2 (1/128)
                    (.cut 3 (0)
                      (.row ⟨18897520424, 25156566546, (.direct 0 12517386), (.chord .universal 0 125687259)⟩)
                      (.cut 3 (1/8)
                        (.row ⟨18897520424, 25156566546, (.direct 10180561190 10387320624), (.chord .universal 0 125687259)⟩)
                        (.row ⟨18897520424, 25156566546, (.direct 30541785600 30807130356), (.variance 650615779990)⟩)))
                    (.cut 3 (0)
                      (.row ⟨18897520424, 25156566546, (.direct 0 12517386), (.chord .universal 125687259 377061750)⟩)
                      (.cut 1 (1703/320000)
                        (.row ⟨18897520424, 22266444609, (.direct 30541785600 30747374850), (.chord .universal 125687259 377061750)⟩)
                        (.row ⟨22266444608, 25156566546, (.direct 30541785600 30807130356), (.chord .universal 125687259 377061750)⟩)))))
                (.cut 1 (121/32000)
                  (.row ⟨8409823756, 18897520425, (.direct 30541785600 30687754311), (.chord .universal 377061750 1131185174)⟩)
                  (.cut 3 (0)
                    (.row ⟨18897520424, 25156566546, (.direct 0 12517386), (.chord .universal 377061750 1131185174)⟩)
                    (.cut 1 (1703/320000)
                      (.row ⟨18897520424, 22266444609, (.direct 30541785600 30747374850), (.chord .universal 377061750 1131185174)⟩)
                      (.row ⟨22266444608, 25156566546, (.direct 30541785600 30807130356), (.chord .universal 377061750 1131185174)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk008
