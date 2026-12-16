/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk014

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).upperChild 3 (3/4)).upperChild 3 (2)).lowerChild 2 (1/2)).lowerChild 2 (1/8)).upperChild 0 (9/34)).lowerChild 0 (27/68)

def tree : CertTree :=
(.cut 1 (507/20000)
                (.cut 1 (521/40000)
                  (.cut 1 (549/80000)
                    (.cut 3 (5)
                      (.cut 1 (121/32000)
                        (.cut 3 (7/2)
                          (.cut 1 (717/320000)
                            (.cut 3 (11/4)
                              (.row ⟨8409823756, 14699990036, (.direct 824633666698 824345467319), (.variance 206178173701)⟩)
                              (.row ⟨8409823756, 14699990036, (.direct 1366046989981 1365440247419), (.variance 180656460661)⟩))
                            (.row ⟨14699990035, 18897520425, (.direct 824633666698 824145016759), (.variance 206191303840)⟩))
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 2002014560937 2001017627166), (.variance 163452346974)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 2002014560937 2000322468416), (.variance 163467219387)⟩)))
                        (.cut 3 (7/2)
                          (.row ⟨18897520424, 25156566546, (.direct 824633666698 823743240178), (.variance 206217633601)⟩)
                          (.row ⟨18897520424, 25156566546, (.direct 2002014560937 1998929195413), (.variance 163497047088)⟩)))
                      (.cut 1 (121/32000)
                        (.cut 3 (13/2)
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 3523554676644 3521593107472), (.variance 140964147055)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 3523554676644 3520222845779), (.variance 140978513246)⟩))
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 5340438828596 5337298739537), (.variance 126421855177)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 5340438828596 5335102132711), (.variance 126435483040)⟩)))
                        (.row ⟨18897520424, 25156566546, (.direct 3523554676644 3517476560195), (.variance 141007327294)⟩)))
                    (.cut 3 (5)
                      (.cut 3 (7/2)
                        (.cut 3 (11/4)
                          (.row ⟨25156566545, 34216307999, (.direct 824633666698 822936167378), (.variance 206270572781)⟩)
                          (.row ⟨25156566545, 34216307999, (.direct 1366046989981 1362469325800), (.variance 180759530294)⟩))
                        (.row ⟨25156566545, 34216307999, (.direct 2002014560937 1996130769299), (.variance 163557036163)⟩))
                      (.row ⟨25156566545, 34216307999, (.direct 3523554676644 3511960828624), (.variance 141065284247)⟩)))
                  (.cut 3 (5)
                    (.cut 3 (7/2)
                      (.cut 3 (11/4)
                        (.row ⟨34216307998, 47103074780, (.direct 824633666698 821307799334), (.variance 206377583760)⟩)
                        (.row ⟨34216307998, 47103074780, (.direct 1366046989981 1359037229189), (.variance 180878953014)⟩))
                      (.row ⟨34216307998, 47103074780, (.direct 2002014560937 1990485927116), (.variance 163678366627)⟩))
                    (.cut 1 (307/16000)
                      (.row ⟨34216307998, 41208676243, (.direct 3523554676644 3506414002321), (.variance 141123683878)⟩)
                      (.row ⟨41208676242, 47103074780, (.direct 3523554676644 3500835821808), (.variance 141182531304)⟩))))
                (.cut 3 (5)
                  (.cut 3 (7/2)
                    (.cut 3 (11/4)
                      (.cut 1 (1507/40000)
                        (.row ⟨47103074779, 56969892572, (.direct 824633666698 819660189539), (.variance 206486132076)⟩)
                        (.row ⟨56969892571, 65259754745, (.direct 824633666698 817992996944), (.variance 206596251171)⟩))
                      (.cut 1 (1507/40000)
                        (.row ⟨47103074779, 56969892572, (.direct 1366046989981 1355565276241), (.variance 181000150411)⟩)
                        (.row ⟨56969892571, 65259754745, (.direct 1366046989981 1352052775593), (.variance 181123162475)⟩)))
                    (.cut 1 (1507/40000)
                      (.row ⟨47103074779, 56969892572, (.direct 2002014560937 1984776190243), (.variance 163801534442)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 2002014560937 1979000447570), (.variance 163926581832)⟩)))
                  (.cut 1 (1507/40000)
                    (.cut 3 (13/2)
                      (.row ⟨47103074779, 56969892572, (.direct 3523554676644 3489584346028), (.variance 141301590400)⟩)
                      (.row ⟨47103074779, 56969892572, (.direct 5340438828596 5285991667949), (.variance 126742028432)⟩))
                    (.row ⟨56969892571, 65259754745, (.direct 3523554676644 3478204268108), (.variance 141422504079)⟩))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk014
