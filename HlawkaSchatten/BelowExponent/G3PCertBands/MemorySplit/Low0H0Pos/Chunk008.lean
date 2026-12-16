/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk008

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).upperChild 3 (3/4)).lowerChild 3 (2)).upperChild 3 (5/4)).lowerChild 2 (1/2)).lowerChild 2 (1/8)).lowerChild 0 (9/34)

def tree : CertTree :=
(.cut 1 (507/20000)
                (.cut 1 (521/40000)
                  (.cut 1 (549/80000)
                    (.cut 1 (121/32000)
                      (.cut 3 (13/8)
                        (.cut 1 (717/320000)
                          (.cut 3 (23/16)
                            (.cut 2 (1/16)
                              (.row ⟨8409823756, 14699990036, (.direct 391506126583 391469711511), (.variance 250570370809)⟩)
                              (.row ⟨8409823756, 14699990036, (.direct 391506126583 391469711511), (.variance 250570370809)⟩))
                            (.row ⟨8409823756, 14699990036, (.direct 488587506629 488518407999), (.variance 236452392492)⟩))
                          (.row ⟨14699990035, 18897520425, (.direct 391506126583 391444330537), (.variance 250574625026)⟩))
                        (.cut 1 (717/320000)
                          (.row ⟨8409823756, 14699990036, (.direct 593382169971 593276197276), (.variance 224723960886)⟩)
                          (.row ⟨14699990035, 18897520425, (.direct 593382169971 593202222662), (.variance 224731298778)⟩)))
                      (.cut 3 (13/8)
                        (.cut 3 (23/16)
                          (.row ⟨18897520424, 25156566546, (.direct 391506126583 391393452706), (.variance 250583153931)⟩)
                          (.row ⟨18897520424, 25156566546, (.direct 488587506629 488373591422), (.variance 236470750446)⟩))
                        (.row ⟨18897520424, 25156566546, (.direct 593382169971 593053940607), (.variance 224746011054)⟩)))
                    (.cut 3 (13/8)
                      (.cut 3 (23/16)
                        (.row ⟨25156566545, 34216307999, (.direct 391506126583 391291231039), (.variance 250600294089)⟩)
                        (.row ⟨25156566545, 34216307999, (.direct 488587506629 488179479518), (.variance 236495368195)⟩))
                      (.row ⟨25156566545, 34216307999, (.direct 593382169971 592756038198), (.variance 224775582426)⟩)))
                  (.cut 3 (13/8)
                    (.cut 3 (23/16)
                      (.cut 1 (307/16000)
                        (.row ⟨34216307998, 41208676243, (.direct 391506126583 391188383277), (.variance 250617544932)⟩)
                        (.row ⟨41208676242, 47103074780, (.direct 391506126583 391084903650), (.variance 250634907535)⟩))
                      (.row ⟨34216307998, 47103074780, (.direct 488587506629 487787707785), (.variance 236545091293)⟩))
                    (.row ⟨34216307998, 47103074780, (.direct 593382169971 592154823546), (.variance 224835319332)⟩)))
                (.cut 3 (13/8)
                  (.cut 3 (23/16)
                    (.cut 1 (1507/40000)
                      (.row ⟨47103074779, 56969892572, (.direct 391506126583 390876025380), (.variance 250669972397)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 391506126583 390664548646), (.variance 250705497565)⟩))
                    (.cut 1 (1507/40000)
                      (.row ⟨47103074779, 56969892572, (.direct 488587506629 487391133053), (.variance 236595475329)⟩)
                      (.row ⟨56969892571, 65259754745, (.direct 488587506629 486989666534), (.variance 236646533577)⟩)))
                  (.cut 1 (1507/40000)
                    (.row ⟨47103074779, 56969892572, (.direct 593382169971 591546286123), (.variance 224895861818)⟩)
                    (.row ⟨56969892571, 65259754745, (.direct 593382169971 590930291518), (.variance 224957226302)⟩))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk008
