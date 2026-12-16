/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk018

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).upperChild 1 (507/20000)).upperChild 2 (1/16)).lowerChild 3 (0)).upperChild 1 (1507/40000)).upperChild 1 (3507/80000)

def tree : CertTree :=
(.cut 0 (27/68)
                (.cut 1 (7507/160000)
                  (.cut 2 (3/32)
                    (.row ⟨61266886282, 63297436706, (.direct 0 172461889), (.chord .universal 3393555298 6452870597)⟩)
                    (.cut 3 (-1/8)
                      (.row ⟨61266886282, 63297436706, (.direct 10180561190 8830652703), (.variance 676292690121)⟩)
                      (.row ⟨61266886282, 63297436706, (.direct 0 172461889), (.chord .universal 6452870597 10180665226)⟩)))
                  (.cut 3 (-1/8)
                    (.row ⟨63297436705, 65259754745, (.direct 10180561190 8742286297), (.variance 678076101811)⟩)
                    (.cut 2 (3/32)
                      (.row ⟨63297436705, 65259754745, (.direct 0 191232749), (.chord .universal 3393555298 6452870597)⟩)
                      (.cut 0 (45/136)
                        (.row ⟨63297436705, 65259754745, (.direct 0 143239558), (.chord .universal 6452870597 10180665226)⟩)
                        (.row ⟨63297436705, 65259754745, (.direct 0 191232749), (.chord .universal 6452870597 10180665226)⟩)))))
                (.cut 1 (7507/160000)
                  (.cut 3 (-1/8)
                    (.row ⟨61266886282, 63297436706, (.direct 10180561190 8396559592), (.variance 685278606737)⟩)
                    (.cut 0 (63/136)
                      (.cut 2 (3/32)
                        (.row ⟨61266886282, 63297436706, (.direct 0 220191872), (.chord .universal 3393555298 6452870597)⟩)
                        (.row ⟨61266886282, 63297436706, (.direct 0 220191872), (.chord .universal 6452870597 10180665226)⟩))
                      (.cut 2 (3/32)
                        (.row ⟨61266886282, 63297436706, (.direct 0 272092355), (.chord .universal 3393555298 6452870597)⟩)
                        (.cut 1 (14521/320000)
                          (.cut 3 (-1/16)
                            (.row ⟨61266886282, 62291125486, (.direct 3393509060 2340554313), (.variance 957507815556)⟩)
                            (.row ⟨61266886282, 62291125486, (.direct 0 257745923), (.chord .universal 6452870597 10180665226)⟩))
                          (.cut 3 (-1/16)
                            (.row ⟨62291125485, 63297436706, (.direct 3393509060 2306580335), (.variance 961180988337)⟩)
                            (.row ⟨62291125485, 63297436706, (.direct 0 272092355), (.chord .universal 6452870597 10180665226)⟩))))))
                  (.cut 3 (-1/8)
                    (.row ⟨63297436705, 65259754745, (.direct 10180561190 8280990230), (.variance 687770166917)⟩)
                    (.cut 0 (63/136)
                      (.cut 1 (15507/320000)
                        (.cut 2 (3/32)
                          (.row ⟨63297436705, 64286707469, (.direct 0 232051124), (.chord .universal 3393555298 6452870597)⟩)
                          (.row ⟨63297436705, 64286707469, (.direct 0 232051124), (.chord .universal 6452870597 10180665226)⟩))
                        (.cut 2 (3/32)
                          (.row ⟨64286707468, 65259754745, (.direct 0 244157693), (.chord .universal 3393555298 6452870597)⟩)
                          (.row ⟨64286707468, 65259754745, (.direct 0 244157693), (.chord .universal 6452870597 10180665226)⟩)))
                      (.cut 1 (15507/320000)
                        (.cut 2 (3/32)
                          (.row ⟨63297436705, 64286707469, (.direct 0 286746900), (.chord .universal 3393555298 6452870597)⟩)
                          (.cut 3 (-1/16)
                            (.row ⟨63297436705, 64286707469, (.direct 3393509060 2272736843), (.variance 964908566481)⟩)
                            (.cut 0 (135/272)
                              (.row ⟨63297436705, 64286707469, (.direct 0 258865550), (.chord .universal 6452870597 10180665226)⟩)
                              (.row ⟨63297436705, 64286707469, (.direct 0 286746900), (.chord .universal 6452870597 10180665226)⟩))))
                        (.cut 2 (3/32)
                          (.row ⟨64286707468, 65259754745, (.direct 0 301707057), (.chord .universal 3393555298 6452870597)⟩)
                          (.cut 3 (-1/16)
                            (.row ⟨64286707468, 65259754745, (.direct 3393509060 2239025299), (.variance 968691904957)⟩)
                            (.cut 0 (135/272)
                              (.row ⟨64286707468, 65259754745, (.direct 0 272371082), (.chord .universal 6452870597 10180665226)⟩)
                              (.cut 1 (31507/640000)
                                (.row ⟨64286707468, 64775210523, (.direct 0 294188928), (.chord .universal 6452870597 10180665226)⟩)
                                (.row ⟨64775210522, 65259754745, (.direct 0 301707057), (.chord .universal 6452870597 10180665226)⟩))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk018
