/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk003

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart2Box).lowerChild 2 (5/16)).upperChild 0 (9/34)).lowerChild 2 (7/32)).upperChild 1 (507/20000)).lowerChild 3 (0)).upperChild 1 (1507/40000)

def tree : CertTree :=
(.cut 1 (3507/80000)
                (.cut 0 (27/68)
                  (.cut 1 (6521/160000)
                    (.row ⟨56969892571, 59160666715, (.direct 0 137277922), (.chord .universal 10180665226 24716235638)⟩)
                    (.row ⟨59160666714, 61266886283, (.direct 0 154472301), (.chord .universal 10180665226 24716235638)⟩))
                  (.cut 1 (6521/160000)
                    (.cut 3 (-1/8)
                      (.row ⟨56969892571, 59160666715, (.direct 10180561190 8628362067), (.variance 680409179927)⟩)
                      (.row ⟨56969892571, 59160666715, (.direct 0 216582766), (.chord .universal 10180665226 24716235638)⟩))
                    (.cut 3 (-1/8)
                      (.row ⟨59160666714, 61266886283, (.direct 10180561190 8512352174), (.variance 682825259921)⟩)
                      (.cut 0 (63/136)
                        (.row ⟨59160666714, 61266886283, (.direct 0 197223545), (.chord .universal 10180665226 24716235638)⟩)
                        (.cut 1 (2707/64000)
                          (.row ⟨59160666714, 60223752207, (.direct 0 229988204), (.chord .universal 10180665226 24716235638)⟩)
                          (.row ⟨60223752206, 61266886283, (.direct 0 243710262), (.chord .universal 10180665226 24716235638)⟩))))))
                (.cut 0 (27/68)
                  (.cut 1 (7507/160000)
                    (.cut 3 (-1/8)
                      (.row ⟨61266886282, 63297436706, (.direct 10180561190 8830652703), (.variance 676292690121)⟩)
                      (.row ⟨61266886282, 63297436706, (.direct 0 172461889), (.chord .universal 10180665226 24716235638)⟩))
                    (.cut 3 (-1/8)
                      (.row ⟨63297436705, 65259754745, (.direct 10180561190 8742286297), (.variance 678076101811)⟩)
                      (.cut 0 (45/136)
                        (.row ⟨63297436705, 65259754745, (.direct 0 143239558), (.chord .universal 10180665226 24716235638)⟩)
                        (.row ⟨63297436705, 65259754745, (.direct 0 191232749), (.chord .universal 10180665226 24716235638)⟩))))
                  (.cut 2 (11/64)
                    (.cut 1 (7507/160000)
                      (.cut 3 (-1/8)
                        (.row ⟨61266886282, 63297436706, (.direct 10180561190 8396559592), (.variance 685278606737)⟩)
                        (.cut 0 (63/136)
                          (.row ⟨61266886282, 63297436706, (.direct 0 220191872), (.chord .universal 10180665226 16864782083)⟩)
                          (.cut 1 (14521/320000)
                            (.row ⟨61266886282, 62291125486, (.direct 0 257745923), (.chord .universal 10180665226 16864782083)⟩)
                            (.cut 3 (-1/16)
                              (.row ⟨62291125485, 63297436706, (.direct 3393509060 2306580335), (.variance 961180988337)⟩)
                              (.row ⟨62291125485, 63297436706, (.direct 0 272092355), (.chord .universal 10180665226 16864782083)⟩)))))
                      (.cut 3 (-1/8)
                        (.row ⟨63297436705, 65259754745, (.direct 10180561190 8280990230), (.variance 687770166917)⟩)
                        (.cut 0 (63/136)
                          (.cut 1 (15507/320000)
                            (.row ⟨63297436705, 64286707469, (.direct 0 232051124), (.chord .universal 10180665226 16864782083)⟩)
                            (.row ⟨64286707468, 65259754745, (.direct 0 244157693), (.chord .universal 10180665226 16864782083)⟩))
                          (.cut 1 (15507/320000)
                            (.cut 3 (-1/16)
                              (.row ⟨63297436705, 64286707469, (.direct 3393509060 2272736843), (.variance 964908566481)⟩)
                              (.cut 3 (-1/32)
                                (.row ⟨63297436705, 64286707469, (.direct 1131165907 459174895), (.chord (.secant 486608782097 111577781621 247027824070 65715046887) 10180665226 16864782083)⟩)
                                (.row ⟨63297436705, 64286707469, (.direct 0 286746900), (.chord (.secant 603213497325 53974460303 151819242115 14786737878) 10180665226 16864782083)⟩)))
                            (.cut 3 (-1/16)
                              (.row ⟨64286707468, 65259754745, (.direct 3393509060 2239025299), (.chord .universal 10180665226 16864782083)⟩)
                              (.cut 3 (-1/32)
                                (.row ⟨64286707468, 65259754745, (.direct 1131165907 441125317), (.chord (.secant 487992960754 110775499215 245695981688 64899139164) 10180665226 16864782083)⟩)
                                (.row ⟨64286707468, 65259754745, (.direct 0 301707057), (.chord (.secant 605211515521 53157459524 150739497970 14331646293) 10180665226 16864782083)⟩)))))))
                    (.cut 1 (7507/160000)
                      (.cut 0 (63/136)
                        (.row ⟨61266886282, 63297436706, (.direct 0 220191872), (.chord .universal 16864782083 24716235638)⟩)
                        (.row ⟨61266886282, 63297436706, (.direct 0 272092355), (.chord .universal 16864782083 24716235638)⟩))
                      (.cut 3 (-1/8)
                        (.row ⟨63297436705, 65259754745, (.direct 10180561190 8280990230), (.variance 687770166917)⟩)
                        (.cut 0 (63/136)
                          (.row ⟨63297436705, 65259754745, (.direct 0 244157693), (.chord .universal 16864782083 24716235638)⟩)
                          (.row ⟨63297436705, 65259754745, (.direct 0 301707057), (.chord .universal 16864782083 24716235638)⟩)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk003
