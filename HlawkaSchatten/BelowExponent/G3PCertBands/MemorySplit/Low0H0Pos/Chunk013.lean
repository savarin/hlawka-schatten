/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk013

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).upperChild 3 (3/4)).upperChild 3 (2)).lowerChild 2 (1/2)).lowerChild 2 (1/8)).lowerChild 0 (9/34)).upperChild 0 (9/68)

def tree : CertTree :=
(.cut 1 (507/20000)
                (.cut 1 (521/40000)
                  (.cut 1 (549/80000)
                    (.cut 3 (5)
                      (.cut 1 (121/32000)
                        (.cut 3 (7/2)
                          (.cut 1 (717/320000)
                            (.cut 3 (11/4)
                              (.row ⟨8409823756, 14699990036, (.direct 824633666698 824442465884), (.variance 206171821438)⟩)
                              (.row ⟨8409823756, 14699990036, (.direct 1366046989981 1365644747299), (.variance 180649376396)⟩))
                            (.row ⟨14699990035, 18897520425, (.direct 824633666698 824308824374), (.variance 206180573628)⟩))
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 2002014560937 2001354025958), (.variance 163445152309)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 2002014560937 2000890548130), (.variance 163455065250)⟩)))
                        (.cut 3 (7/2)
                          (.row ⟨18897520424, 25156566546, (.direct 824633666698 824040945636), (.variance 206198122414)⟩)
                          (.row ⟨18897520424, 25156566546, (.direct 2002014560937 1999961562284), (.variance 163474943282)⟩)))
                      (.cut 1 (121/32000)
                        (.cut 3 (13/2)
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 3523554676644 3522256207294), (.variance 140957197471)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 3523554676644 3521342614143), (.variance 140966772767)⟩))
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 5340438828596 5338361732511), (.variance 126415262854)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 5340438828596 5336897183233), (.variance 126424345925)⟩)))
                        (.row ⟨18897520424, 25156566546, (.direct 3523554676644 3519511454225), (.variance 140985974448)⟩)))
                    (.cut 3 (5)
                      (.cut 3 (7/2)
                        (.cut 3 (11/4)
                          (.row ⟨25156566545, 34216307999, (.direct 824633666698 823502792882), (.variance 206233398668)⟩)
                          (.row ⟨25156566545, 34216307999, (.direct 1366046989981 1363663757970), (.variance 180718058023)⟩))
                        (.row ⟨25156566545, 34216307999, (.direct 2002014560937 1998095428418), (.variance 163514909228)⟩))
                      (.row ⟨25156566545, 34216307999, (.direct 3523554676644 3515833159564), (.variance 141024583446)⟩)))
                  (.cut 3 (5)
                    (.cut 3 (7/2)
                      (.cut 3 (11/4)
                        (.row ⟨34216307998, 47103074780, (.direct 824633666698 822416805961), (.variance 206304674460)⟩)
                        (.row ⟨34216307998, 47103074780, (.direct 1366046989981 1361374597952), (.variance 180797581013)⟩))
                      (.row ⟨34216307998, 47103074780, (.direct 2002014560937 1994330177098), (.variance 163595691090)⟩))
                    (.cut 1 (307/16000)
                      (.row ⟨34216307998, 41208676243, (.direct 3523554676644 3512133410858), (.variance 141063469086)⟩)
                      (.row ⟨41208676242, 47103074780, (.direct 3523554676644 3508412021102), (.variance 141102634360)⟩))))
                (.cut 3 (5)
                  (.cut 3 (7/2)
                    (.cut 3 (11/4)
                      (.cut 1 (1507/40000)
                        (.row ⟨47103074779, 56969892572, (.direct 824633666698 821317716287), (.variance 206376931241)⟩)
                        (.row ⟨56969892571, 65259754745, (.direct 824633666698 820205285889), (.variance 206450189423)⟩))
                      (.cut 1 (1507/40000)
                        (.row ⟨47103074779, 56969892572, (.direct 1366046989981 1359058128985), (.variance 180878224636)⟩)
                        (.row ⟨56969892571, 65259754745, (.direct 1366046989981 1356713861515), (.variance 180960012789)⟩)))
                    (.cut 1 (1507/40000)
                      (.row ⟨47103074779, 56969892572, (.direct 2002014560937 1990520299500), (.variance 163677626512)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 2002014560937 1986665001788), (.variance 163760740433)⟩)))
                  (.cut 1 (1507/40000)
                    (.cut 3 (13/2)
                      (.row ⟨47103074779, 56969892572, (.direct 3523554676644 3500903559589), (.variance 141181815990)⟩)
                      (.row ⟨47103074779, 56969892572, (.direct 5340438828596 5304134171174), (.variance 126628366682)⟩))
                    (.row ⟨56969892571, 65259754745, (.direct 3523554676644 3493306235193), (.variance 141262153147)⟩))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk013
