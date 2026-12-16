/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk016

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).upperChild 3 (3/4)).upperChild 3 (2)).lowerChild 2 (1/2)).upperChild 2 (1/8)

def tree : CertTree :=
(.cut 0 (9/34)
            (.cut 0 (9/68)
              (.cut 1 (507/20000)
                (.cut 1 (521/40000)
                  (.row ⟨8409823756, 34216307999, (.direct 824633666698 824069562314), (.variance 206196247386)⟩)
                  (.cut 3 (5)
                    (.row ⟨34216307998, 47103074780, (.direct 824633666698 823526364799), (.variance 206231852905)⟩)
                    (.row ⟨34216307998, 47103074780, (.direct 3523554676644 3515994263359), (.variance 141022891363)⟩)))
                (.cut 3 (5)
                  (.cut 3 (7/2)
                    (.row ⟨47103074779, 65259754745, (.direct 824633666698 822419779310), (.variance 206304479151)⟩)
                    (.row ⟨47103074779, 65259754745, (.direct 2002014560937 1994340484992), (.variance 163595469676)⟩))
                  (.cut 1 (1507/40000)
                    (.cut 3 (13/2)
                      (.row ⟨47103074779, 56969892572, (.direct 3523554676644 3512236296448), (.variance 141062387024)⟩)
                      (.row ⟨47103074779, 56969892572, (.direct 5340438828596 5322299606309), (.variance 126515051714)⟩))
                    (.cut 3 (13/2)
                      (.row ⟨56969892571, 65259754745, (.direct 3523554676644 3508432336642), (.variance 141102420409)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 5340438828596 5316202035162), (.variance 126553033538)⟩)))))
              (.cut 1 (507/20000)
                (.cut 1 (521/40000)
                  (.row ⟨8409823756, 34216307999, (.direct 824633666698 823502792882), (.variance 206233398668)⟩)
                  (.cut 3 (5)
                    (.row ⟨34216307998, 47103074780, (.direct 824633666698 822416805961), (.variance 206304674460)⟩)
                    (.row ⟨34216307998, 47103074780, (.direct 3523554676644 3508412021102), (.variance 141102634360)⟩)))
                (.cut 3 (5)
                  (.cut 3 (7/2)
                    (.row ⟨47103074779, 65259754745, (.direct 824633666698 820205285889), (.variance 206450189423)⟩)
                    (.row ⟨47103074779, 65259754745, (.direct 2002014560937 1986665001788), (.variance 163760740433)⟩))
                  (.cut 1 (1507/40000)
                    (.row ⟨47103074779, 56969892572, (.direct 3523554676644 3500903559589), (.variance 141181815990)⟩)
                    (.cut 3 (13/2)
                      (.row ⟨56969892571, 65259754745, (.direct 3523554676644 3493306235193), (.variance 141262153147)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 5340438828596 5291956995337), (.variance 126704601745)⟩))))))
            (.cut 0 (27/68)
              (.cut 1 (507/20000)
                (.cut 1 (521/40000)
                  (.row ⟨8409823756, 34216307999, (.direct 824633666698 822936167378), (.variance 206270572781)⟩)
                  (.row ⟨34216307998, 47103074780, (.direct 824633666698 821307799334), (.variance 206377583760)⟩))
                (.cut 3 (5)
                  (.cut 3 (7/2)
                    (.row ⟨47103074779, 65259754745, (.direct 824633666698 817992996944), (.variance 206596251171)⟩)
                    (.row ⟨47103074779, 65259754745, (.direct 2002014560937 1979000447570), (.variance 163926581832)⟩))
                  (.cut 1 (1507/40000)
                    (.row ⟨47103074779, 56969892572, (.direct 3523554676644 3489584346028), (.variance 141301590400)⟩)
                    (.cut 3 (13/2)
                      (.row ⟨56969892571, 65259754745, (.direct 3523554676644 3478204268108), (.variance 141422504079)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 5340438828596 5267752882317), (.variance 126856790655)⟩)))))
              (.cut 1 (507/20000)
                (.cut 0 (63/136)
                  (.row ⟨8409823756, 47103074780, (.direct 824633666698 820753503159), (.variance 206414071370)⟩)
                  (.row ⟨8409823756, 47103074780, (.direct 824633666698 820199345111), (.variance 206450580985)⟩))
                (.cut 3 (5)
                  (.cut 3 (7/2)
                    (.row ⟨47103074779, 65259754745, (.direct 824633666698 815782914033), (.variance 206742665845)⟩)
                    (.row ⟨47103074779, 65259754745, (.direct 2002014560937 1971346833404), (.variance 164092997243)⟩))
                  (.cut 1 (1507/40000)
                    (.row ⟨47103074779, 56969892572, (.direct 3523554676644 3478278667237), (.variance 141421711965)⟩)
                    (.cut 3 (13/2)
                      (.row ⟨56969892571, 65259754745, (.direct 3523554676644 3463126462783), (.variance 141583477297)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 5340438828596 5243589745260), (.variance 127009604617)⟩)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk016
