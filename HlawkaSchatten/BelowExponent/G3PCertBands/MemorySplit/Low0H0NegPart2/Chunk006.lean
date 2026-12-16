/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk006

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart2Box).lowerChild 2 (5/16)).upperChild 0 (9/34)).upperChild 2 (7/32)

def tree : CertTree :=
(.cut 1 (507/20000)
          (.row ⟨8409823756, 47103074780, (.direct 30541785600 31534867434), (.chord .universal 24716235638 43500686443)⟩)
          (.cut 0 (27/68)
            (.row ⟨47103074779, 65259754745, (.direct 30541785600 32033668654), (.chord .universal 24716235638 43500686443)⟩)
            (.cut 3 (0)
              (.cut 1 (1507/40000)
                (.row ⟨47103074779, 56969892572, (.direct 0 190734862), (.chord .universal 24716235638 43500686443)⟩)
                (.row ⟨56969892571, 65259754745, (.direct 0 301707057), (.chord .universal 24716235638 43500686443)⟩))
              (.cut 1 (1507/40000)
                (.row ⟨47103074779, 56969892572, (.direct 30541785600 32031195657), (.chord .universal 24716235638 43500686443)⟩)
                (.cut 3 (1/8)
                  (.cut 1 (3507/80000)
                    (.row ⟨56969892571, 61266886283, (.direct 10180561190 11552922688), (.chord .universal 24716235638 43500686443)⟩)
                    (.row ⟨61266886282, 65259754745, (.direct 10180561190 11756018906), (.chord .universal 24716235638 43500686443)⟩))
                  (.row ⟨56969892571, 65259754745, (.direct 30541785600 32536707074), (.variance 637654593671)⟩))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk006
