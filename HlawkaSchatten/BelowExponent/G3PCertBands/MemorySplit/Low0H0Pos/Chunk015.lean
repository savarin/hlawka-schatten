/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk015

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).upperChild 3 (3/4)).upperChild 3 (2)).lowerChild 2 (1/2)).lowerChild 2 (1/8)).upperChild 0 (9/34)).upperChild 0 (27/68)

def tree : CertTree :=
(.cut 1 (507/20000)
                (.cut 1 (521/40000)
                  (.cut 1 (549/80000)
                    (.cut 3 (5)
                      (.cut 1 (121/32000)
                        (.cut 3 (7/2)
                          (.cut 1 (717/320000)
                            (.cut 3 (11/4)
                              (.row ⟨8409823756, 14699990036, (.direct 824633666698 824248472966), (.variance 206184526632)⟩)
                              (.row ⟨8409823756, 14699990036, (.direct 1366046989981 1365235758842), (.variance 180663545874)⟩))
                            (.row ⟨14699990035, 18897520425, (.direct 824633666698 823981221158), (.variance 206202035957)⟩))
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 2002014560937 2000681249245), (.variance 163459542719)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 2002014560937 1999754448239), (.variance 163479376605)⟩)))
                        (.cut 3 (7/2)
                          (.row ⟨18897520424, 25156566546, (.direct 824633666698 823445574423), (.variance 206237151085)⟩)
                          (.row ⟨18897520424, 25156566546, (.direct 2002014560937 1997897025284), (.variance 163519161087)⟩)))
                      (.cut 1 (121/32000)
                        (.cut 3 (13/2)
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 3523554676644 3520930053729), (.variance 140971097807)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 3523554676644 3519103208860), (.variance 140990257058)⟩))
                          (.cut 1 (717/320000)
                            (.row ⟨8409823756, 14699990036, (.direct 5340438828596 5336235824693), (.variance 126428448672)⟩)
                            (.row ⟨14699990035, 18897520425, (.direct 5340438828596 5333307305067), (.variance 126446623501)⟩)))
                        (.row ⟨18897520424, 25156566546, (.direct 3523554676644 3515442100547), (.variance 141028691171)⟩)))
                    (.cut 3 (5)
                      (.cut 3 (7/2)
                        (.cut 3 (11/4)
                          (.row ⟨25156566545, 34216307999, (.direct 824633666698 822369685830), (.variance 206307769750)⟩)
                          (.row ⟨25156566545, 34216307999, (.direct 1366046989981 1361275279968), (.variance 180801035033)⟩))
                        (.row ⟨25156566545, 34216307999, (.direct 2002014560937 1994166823589), (.variance 163599200125)⟩))
                      (.row ⟨25156566545, 34216307999, (.direct 3523554676644 3508090072862), (.variance 141106025125)⟩)))
                  (.cut 3 (5)
                    (.cut 3 (7/2)
                      (.cut 3 (11/4)
                        (.row ⟨34216307998, 47103074780, (.direct 824633666698 820199345111), (.variance 206450580985)⟩)
                        (.row ⟨34216307998, 47103074780, (.direct 1366046989981 1356701343145), (.variance 180960450015)⟩))
                      (.row ⟨34216307998, 47103074780, (.direct 2002014560937 1986644415339), (.variance 163761184789)⟩))
                    (.cut 1 (307/16000)
                      (.row ⟨34216307998, 41208676243, (.direct 3523554676644 3500698034820), (.variance 141183986395)⟩)
                      (.row ⟨41208676242, 47103074780, (.direct 3523554676644 3493265668898), (.variance 141262582703)⟩))))
                (.cut 3 (5)
                  (.cut 3 (7/2)
                    (.cut 3 (11/4)
                      (.cut 1 (1507/40000)
                        (.row ⟨47103074779, 56969892572, (.direct 824633666698 818003898950), (.variance 206595530168)⟩)
                        (.row ⟨56969892571, 65259754745, (.direct 824633666698 815782914033), (.variance 206742665845)⟩))
                      (.cut 1 (1507/40000)
                        (.row ⟨47103074779, 56969892572, (.direct 1366046989981 1352075741974), (.variance 181122356855)⟩)
                        (.row ⟨56969892571, 65259754745, (.direct 1366046989981 1347397612648), (.variance 181286814757)⟩)))
                    (.cut 1 (1507/40000)
                      (.row ⟨47103074779, 56969892572, (.direct 2002014560937 1979038209876), (.variance 163925762766)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 2002014560937 1971346833404), (.variance 164092997243)⟩)))
                  (.cut 1 (1507/40000)
                    (.cut 3 (13/2)
                      (.row ⟨47103074779, 56969892572, (.direct 3523554676644 3478278667237), (.variance 141421711965)⟩)
                      (.row ⟨47103074779, 56969892572, (.direct 5340438828596 5267872117219), (.variance 126856038776)⟩))
                    (.cut 3 (13/2)
                      (.row ⟨56969892571, 65259754745, (.direct 3523554676644 3463126462783), (.variance 141583477297)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 5340438828596 5243589745260), (.variance 127009604617)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk015
