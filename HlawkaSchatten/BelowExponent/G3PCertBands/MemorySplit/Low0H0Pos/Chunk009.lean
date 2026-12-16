/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk009

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).upperChild 3 (3/4)).lowerChild 3 (2)).upperChild 3 (5/4)).lowerChild 2 (1/2)).lowerChild 2 (1/8)).upperChild 0 (9/34)

def tree : CertTree :=
(.cut 1 (507/20000)
                (.cut 1 (521/40000)
                  (.cut 1 (549/80000)
                    (.cut 1 (121/32000)
                      (.cut 3 (13/8)
                        (.cut 1 (717/320000)
                          (.cut 3 (23/16)
                            (.row ⟨8409823756, 14699990036, (.direct 391506126583 391432868399), (.variance 250576546359)⟩)
                            (.row ⟨8409823756, 14699990036, (.direct 488587506629 488448441715), (.variance 236461261046)⟩))
                          (.row ⟨14699990035, 18897520425, (.direct 391506126583 391382108821), (.variance 250585055753)⟩))
                        (.cut 1 (717/320000)
                          (.row ⟨8409823756, 14699990036, (.direct 593382169971 593168815998), (.variance 224734612921)⟩)
                          (.row ⟨14699990035, 18897520425, (.direct 593382169971 593020880058), (.variance 224749291895)⟩)))
                      (.cut 3 (13/8)
                        (.cut 3 (23/16)
                          (.row ⟨18897520424, 25156566546, (.direct 391506126583 391280361571), (.variance 250602116974)⟩)
                          (.row ⟨18897520424, 25156566546, (.direct 488587506629 488158839721), (.variance 236497986512)⟩))
                        (.row ⟨18897520424, 25156566546, (.direct 593382169971 592724363099), (.variance 224778727767)⟩)))
                    (.cut 3 (13/8)
                      (.cut 3 (23/16)
                        (.row ⟨25156566545, 34216307999, (.direct 391506126583 391075949899), (.variance 250636410137)⟩)
                        (.row ⟨25156566545, 34216307999, (.direct 488587506629 487770707421), (.variance 236547250095)⟩))
                      (.row ⟨25156566545, 34216307999, (.direct 593382169971 592128735777), (.variance 224837913154)⟩)))
                  (.cut 3 (13/8)
                    (.cut 3 (23/16)
                      (.cut 1 (307/16000)
                        (.row ⟨34216307998, 41208676243, (.direct 391506126583 390870306132), (.variance 250670932833)⟩)
                        (.row ⟨41208676242, 47103074780, (.direct 391506126583 390663419114), (.variance 250705687376)⟩))
                      (.row ⟨34216307998, 47103074780, (.direct 488587506629 486987522347), (.variance 236646806416)⟩))
                    (.row ⟨34216307998, 47103074780, (.direct 593382169971 590927001693), (.variance 224957554246)⟩)))
                (.cut 3 (13/8)
                  (.cut 3 (23/16)
                    (.cut 1 (1507/40000)
                      (.row ⟨47103074779, 56969892572, (.direct 391506126583 390245870025), (.variance 250775901417)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 391506126583 389823210648), (.variance 250847071403)⟩))
                    (.cut 1 (1507/40000)
                      (.row ⟨47103074779, 56969892572, (.direct 488587506629 486194972568), (.variance 236747759038)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 488587506629 485392889754), (.variance 236850137587)⟩)))
                  (.cut 1 (1507/40000)
                    (.row ⟨47103074779, 56969892572, (.direct 593382169971 589711090226), (.variance 225078919677)⟩)
                    (.row ⟨56969892571, 65259754745, (.direct 593382169971 588480750580), (.variance 225202047082)⟩))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk009
