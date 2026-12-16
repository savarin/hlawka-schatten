/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk002

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).lowerChild 3 (3/4)).upperChild 3 (-1/4)).lowerChild 3 (1/4)).lowerChild 2 (1/2)).lowerChild 2 (1/8)).lowerChild 2 (1/16)).upperChild 1 (507/20000)

def tree : CertTree :=
(.cut 1 (1507/40000)
                  (.cut 2 (1/32)
                    (.cut 1 (2521/80000)
                      (.row ⟨47103074779, 52289153047, (.direct 30541785600 31781897076), (.chord .universal 0 1131185174)⟩)
                      (.row ⟨52289153046, 56969892572, (.direct 30541785600 32031195657), (.chord .universal 0 1131185174)⟩))
                    (.cut 1 (2521/80000)
                      (.cut 1 (4549/160000)
                        (.row ⟨47103074779, 49769341342, (.direct 30541785600 31658100295), (.chord .universal 1131185174 3393555298)⟩)
                        (.row ⟨49769341341, 52289153047, (.direct 30541785600 31781897076), (.chord .universal 1131185174 3393555298)⟩))
                      (.cut 1 (1107/32000)
                        (.row ⟨52289153046, 54683802193, (.direct 30541785600 31906261086), (.chord .universal 1131185174 3393555298)⟩)
                        (.row ⟨54683802192, 56969892572, (.direct 30541785600 32031195657), (.chord .universal 1131185174 3393555298)⟩))))
                  (.cut 1 (3507/80000)
                    (.cut 2 (1/32)
                      (.row ⟨56969892571, 61266886283, (.direct 30541785600 32282789937), (.chord .universal 0 1131185174)⟩)
                      (.cut 1 (6521/160000)
                        (.row ⟨56969892571, 59160666715, (.direct 30541785600 32156704147), (.chord .universal 1131185174 3393555298)⟩)
                        (.row ⟨59160666714, 61266886283, (.direct 30541785600 32282789937), (.chord .universal 1131185174 3393555298)⟩)))
                    (.cut 2 (1/32)
                      (.row ⟨61266886282, 65259754745, (.direct 30541785600 32536707074), (.chord .universal 0 1131185174)⟩)
                      (.cut 1 (7507/160000)
                        (.row ⟨61266886282, 63297436706, (.direct 30541785600 32409456435), (.chord .universal 1131185174 3393555298)⟩)
                        (.row ⟨63297436705, 65259754745, (.direct 30541785600 32536707074), (.chord .universal 1131185174 3393555298)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk002
