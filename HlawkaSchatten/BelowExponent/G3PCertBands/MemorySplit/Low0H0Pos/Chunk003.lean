/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk003

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).lowerChild 3 (3/4)).upperChild 3 (-1/4)).lowerChild 3 (1/4)).lowerChild 2 (1/2)).lowerChild 2 (1/8)).upperChild 2 (1/16)

def tree : CertTree :=
(.cut 1 (507/20000)
                (.cut 1 (521/40000)
                  (.row ⟨8409823756, 34216307999, (.direct 30541785600 31047509872), (.chord .universal 3393555298 10180665226)⟩)
                  (.cut 1 (307/16000)
                    (.row ⟨34216307998, 41208676243, (.direct 30541785600 31290080361), (.chord .universal 3393555298 10180665226)⟩)
                    (.row ⟨41208676242, 47103074780, (.direct 30541785600 31534867434), (.chord .universal 3393555298 10180665226)⟩)))
                (.cut 1 (1507/40000)
                  (.cut 1 (2521/80000)
                    (.cut 1 (4549/160000)
                      (.row ⟨47103074779, 49769341342, (.direct 30541785600 31658100295), (.chord .universal 3393555298 10180665226)⟩)
                      (.row ⟨49769341341, 52289153047, (.direct 30541785600 31781897076), (.chord .universal 3393555298 10180665226)⟩))
                    (.cut 2 (3/32)
                      (.cut 1 (1107/32000)
                        (.row ⟨52289153046, 54683802193, (.direct 30541785600 31906261086), (.chord .universal 3393555298 6452870597)⟩)
                        (.row ⟨54683802192, 56969892572, (.direct 30541785600 32031195657), (.chord .universal 3393555298 6452870597)⟩))
                      (.row ⟨52289153046, 56969892572, (.direct 30541785600 32031195657), (.chord .universal 6452870597 10180665226)⟩)))
                  (.cut 1 (3507/80000)
                    (.cut 2 (3/32)
                      (.cut 1 (6521/160000)
                        (.cut 2 (5/64)
                          (.row ⟨56969892571, 59160666715, (.direct 30541785600 32156704147), (.chord .universal 3393555298 4833410240)⟩)
                          (.row ⟨56969892571, 59160666715, (.direct 30541785600 32156704147), (.chord .universal 4833410240 6452870597)⟩))
                        (.cut 2 (5/64)
                          (.cut 3 (0)
                            (.row ⟨59160666714, 61266886283, (.direct 0 243710262), (.chord .universal 3393555298 4833410240)⟩)
                            (.row ⟨59160666714, 61266886283, (.direct 30541785600 32282789937), (.chord .universal 3393555298 4833410240)⟩))
                          (.cut 3 (0)
                            (.row ⟨59160666714, 61266886283, (.direct 0 243710262), (.chord .universal 4833410240 6452870597)⟩)
                            (.row ⟨59160666714, 61266886283, (.direct 30541785600 32282789937), (.chord .universal 4833410240 6452870597)⟩))))
                      (.cut 1 (6521/160000)
                        (.row ⟨56969892571, 59160666715, (.direct 30541785600 32156704147), (.chord .universal 6452870597 10180665226)⟩)
                        (.row ⟨59160666714, 61266886283, (.direct 30541785600 32282789937), (.chord .universal 6452870597 10180665226)⟩)))
                    (.cut 2 (3/32)
                      (.cut 1 (7507/160000)
                        (.cut 3 (0)
                          (.row ⟨61266886282, 63297436706, (.direct 0 272092355), (.chord .universal 3393555298 6452870597)⟩)
                          (.cut 3 (1/8)
                            (.row ⟨61266886282, 63297436706, (.direct 10180561190 11654147310), (.chord .universal 3393555298 6452870597)⟩)
                            (.row ⟨61266886282, 63297436706, (.direct 30541785600 32409456435), (.variance 651562574406)⟩)))
                        (.cut 3 (0)
                          (.row ⟨63297436705, 65259754745, (.direct 0 301707057), (.chord .universal 3393555298 6452870597)⟩)
                          (.cut 3 (1/8)
                            (.row ⟨63297436705, 65259754745, (.direct 10180561190 11756018906), (.chord .universal 3393555298 6452870597)⟩)
                            (.row ⟨63297436705, 65259754745, (.direct 30541785600 32536707074), (.variance 651562574406)⟩))))
                      (.cut 1 (7507/160000)
                        (.cut 3 (0)
                          (.row ⟨61266886282, 63297436706, (.direct 0 272092355), (.chord .universal 6452870597 10180665226)⟩)
                          (.cut 3 (1/8)
                            (.row ⟨61266886282, 63297436706, (.direct 10180561190 11654147310), (.chord .universal 6452870597 10180665226)⟩)
                            (.row ⟨61266886282, 63297436706, (.direct 30541785600 32409456435), (.variance 651562574406)⟩)))
                        (.cut 3 (0)
                          (.row ⟨63297436705, 65259754745, (.direct 0 301707057), (.chord .universal 6452870597 10180665226)⟩)
                          (.cut 3 (1/8)
                            (.row ⟨63297436705, 65259754745, (.direct 10180561190 11756018906), (.chord .universal 6452870597 10180665226)⟩)
                            (.row ⟨63297436705, 65259754745, (.direct 30541785600 32536707074), (.variance 651562574406)⟩))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk003
