/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk012

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).upperChild 3 (3/4)).upperChild 3 (2)).lowerChild 2 (1/2)).lowerChild 2 (1/8)).lowerChild 0 (9/34)).lowerChild 0 (9/68)

def tree : CertTree :=
(.cut 1 (507/20000)
                (.cut 1 (521/40000)
                  (.cut 1 (549/80000)
                    (.cut 3 (5)
                      (.cut 1 (121/32000)
                        (.cut 3 (7/2)
                          (.cut 1 (717/320000)
                            (.cut 3 (11/4)
                              (.row ⟨8409823756, 14699990036, (.direct 824633666698 824539468661), (.variance 206165469842)⟩)
                              (.row ⟨8409823756, 14699990036, (.direct 1366046989981 1365849258483), (.variance 180642293078)⟩))
                            (.row ⟨14699990035, 18897520425, (.direct 824633666698 824472644005), (.variance 206169845319)⟩))
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 2002014560937 2001690445620), (.variance 163437958723)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 2002014560937 2001458687377), (.variance 163442914194)⟩)))
                        (.cut 3 (7/2)
                          (.row ⟨18897520424, 25156566546, (.direct 824633666698 824338690795), (.variance 206178617519)⟩)
                          (.row ⟨18897520424, 25156566546, (.direct 2002014560937 2000994125873), (.variance 163452849661)⟩)))
                      (.cut 1 (121/32000)
                        (.cut 3 (13/2)
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 3523554676644 3522919353192), (.variance 140950249055)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 3523554676644 3522462513942), (.variance 140955035621)⟩))
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 5340438828596 5339424803612), (.variance 126408671704)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 5340438828596 5338692456614), (.variance 126413212153)⟩)))
                        (.row ⟨18897520424, 25156566546, (.direct 3523554676644 3521546782570), (.variance 140964632622)⟩)))
                    (.cut 3 (5)
                      (.cut 3 (7/2)
                        (.cut 3 (11/4)
                          (.row ⟨25156566545, 34216307999, (.direct 824633666698 824069562314), (.variance 206196247386)⟩)
                          (.row ⟨25156566545, 34216307999, (.direct 1366046989981 1364858576389), (.variance 180676618175)⟩))
                        (.row ⟨25156566545, 34216307999, (.direct 2002014560937 2000060800763), (.variance 163472819264)⟩))
                      (.row ⟨25156566545, 34216307999, (.direct 3523554676644 3519707065229), (.variance 140983922655)⟩)))
                  (.cut 3 (5)
                    (.cut 3 (7/2)
                      (.cut 3 (11/4)
                        (.row ⟨34216307998, 47103074780, (.direct 824633666698 823526364799), (.variance 206231852905)⟩)
                        (.row ⟨34216307998, 47103074780, (.direct 1366046989981 1363713448767), (.variance 180716333686)⟩))
                      (.row ⟨34216307998, 47103074780, (.direct 2002014560937 1998177163903), (.variance 163513157759)⟩))
                    (.cut 1 (307/16000)
                      (.row ⟨34216307998, 41208676243, (.direct 3523554676644 3517856258961), (.variance 141003341801)⟩)
                      (.row ⟨41208676242, 47103074780, (.direct 3523554676644 3515994263359), (.variance 141022891363)⟩))))
                (.cut 3 (5)
                  (.cut 3 (7/2)
                    (.cut 3 (11/4)
                      (.cut 1 (1507/40000)
                        (.row ⟨47103074779, 56969892572, (.direct 824633666698 822976478542), (.variance 206267927054)⟩)
                        (.row ⟨56969892571, 65259754745, (.direct 824633666698 822419779310), (.variance 206304479151)⟩))
                      (.cut 1 (1507/40000)
                        (.row ⟨47103074779, 56969892572, (.direct 1366046989981 1362554297971), (.variance 180756578432)⟩)
                        (.row ⟨56969892571, 65259754745, (.direct 1366046989981 1361380865080), (.variance 180797363069)⟩)))
                    (.cut 1 (1507/40000)
                      (.row ⟨47103074779, 56969892572, (.direct 2002014560937 1996270533011), (.variance 163554037570)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 2002014560937 1994340484992), (.variance 163595469676)⟩)))
                  (.cut 1 (1507/40000)
                    (.row ⟨47103074779, 56969892572, (.direct 3523554676644 3512236296448), (.variance 141062387024)⟩)
                    (.row ⟨56969892571, 65259754745, (.direct 3523554676644 3508432336642), (.variance 141102420409)⟩))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk012
