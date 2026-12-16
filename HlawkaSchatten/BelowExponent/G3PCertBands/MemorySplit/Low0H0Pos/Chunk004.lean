/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk004

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).lowerChild 3 (3/4)).upperChild 3 (-1/4)).lowerChild 3 (1/4)).lowerChild 2 (1/2)).upperChild 2 (1/8)

def tree : CertTree :=
(.cut 2 (5/16)
              (.cut 1 (507/20000)
                (.row ⟨8409823756, 47103074780, (.direct 30541785600 31534867434), (.chord .universal 10180665226 43500686443)⟩)
                (.cut 1 (1507/40000)
                  (.row ⟨47103074779, 56969892572, (.direct 30541785600 32031195657), (.chord .universal 10180665226 43500686443)⟩)
                  (.cut 2 (7/32)
                    (.cut 1 (3507/80000)
                      (.row ⟨56969892571, 61266886283, (.direct 30541785600 32282789937), (.chord .universal 10180665226 24716235638)⟩)
                      (.cut 1 (7507/160000)
                        (.row ⟨61266886282, 63297436706, (.direct 30541785600 32409456435), (.chord .universal 10180665226 24716235638)⟩)
                        (.cut 2 (11/64)
                          (.row ⟨63297436705, 65259754745, (.direct 30541785600 32536707074), (.chord .universal 10180665226 16864782083)⟩)
                          (.row ⟨63297436705, 65259754745, (.direct 30541785600 32536707074), (.chord .universal 16864782083 24716235638)⟩))))
                    (.row ⟨56969892571, 65259754745, (.direct 30541785600 32536707074), (.chord .universal 24716235638 43500686443)⟩))))
              (.row ⟨8409823756, 65259754745, (.direct 30541785600 32536707074), (.chord .universal 43500686443 91625974997)⟩))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk004
