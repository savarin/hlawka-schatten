/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk006

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).lowerChild 0 (9/34)).upperChild 2 (1/16)).upperChild 1 (507/20000)).lowerChild 3 (0)

def tree : CertTree :=
(.cut 1 (1507/40000)
            (.cut 1 (2521/80000)
              (.cut 1 (4549/160000)
                (.row ⟨47103074779, 49769341342, (.direct 0 40392500), (.chord .universal 3393555298 10180665226)⟩)
                (.row ⟨49769341341, 52289153047, (.direct 0 47665527), (.chord .universal 3393555298 10180665226)⟩))
              (.cut 1 (1107/32000)
                (.row ⟨52289153046, 54683802193, (.direct 0 55398385), (.chord .universal 3393555298 10180665226)⟩)
                (.cut 0 (9/68)
                  (.row ⟨54683802192, 56969892572, (.direct 0 21192766), (.chord .universal 3393555298 10180665226)⟩)
                  (.row ⟨54683802192, 56969892572, (.direct 0 63578292), (.chord .universal 3393555298 10180665226)⟩))))
            (.cut 1 (3507/80000)
              (.cut 0 (9/68)
                (.row ⟨56969892571, 61266886283, (.direct 0 27078922), (.chord .universal 3393555298 10180665226)⟩)
                (.cut 1 (6521/160000)
                  (.row ⟨56969892571, 59160666715, (.direct 0 72194260), (.chord .universal 3393555298 10180665226)⟩)
                  (.row ⟨59160666714, 61266886283, (.direct 0 81236760), (.chord .universal 3393555298 10180665226)⟩)))
              (.cut 0 (9/68)
                (.cut 1 (7507/160000)
                  (.row ⟨61266886282, 63297436706, (.direct 0 30232488), (.chord .universal 3393555298 10180665226)⟩)
                  (.row ⟨63297436705, 65259754745, (.direct 0 33523011), (.chord .universal 3393555298 10180665226)⟩))
                (.cut 1 (7507/160000)
                  (.cut 2 (3/32)
                    (.row ⟨61266886282, 63297436706, (.direct 0 90697458), (.chord .universal 3393555298 6452870597)⟩)
                    (.row ⟨61266886282, 63297436706, (.direct 0 90697458), (.chord .universal 6452870597 10180665226)⟩))
                  (.cut 2 (3/32)
                    (.row ⟨63297436705, 65259754745, (.direct 0 100569026), (.chord .universal 3393555298 6452870597)⟩)
                    (.row ⟨63297436705, 65259754745, (.direct 0 100569026), (.chord .universal 6452870597 10180665226)⟩))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk006
