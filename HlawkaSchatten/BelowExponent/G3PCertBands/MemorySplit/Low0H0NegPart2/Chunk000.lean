/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk000

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart2Box).lowerChild 2 (5/16)).lowerChild 0 (9/34)

def tree : CertTree :=
(.cut 1 (507/20000)
        (.row ⟨8409823756, 47103074780, (.direct 30541785600 31036965229), (.chord .universal 10180665226 43500686443)⟩)
        (.cut 3 (0)
          (.cut 1 (1507/40000)
            (.row ⟨47103074779, 56969892572, (.direct 0 63578292), (.chord .universal 10180665226 43500686443)⟩)
            (.cut 1 (3507/80000)
              (.cut 0 (9/68)
                (.row ⟨56969892571, 61266886283, (.direct 0 27078922), (.chord .universal 10180665226 43500686443)⟩)
                (.row ⟨56969892571, 61266886283, (.direct 0 81236760), (.chord .universal 10180665226 43500686443)⟩))
              (.cut 0 (9/68)
                (.row ⟨61266886282, 65259754745, (.direct 0 33523011), (.chord .universal 10180665226 43500686443)⟩)
                (.cut 2 (7/32)
                  (.cut 1 (7507/160000)
                    (.row ⟨61266886282, 63297436706, (.direct 0 90697458), (.chord .universal 10180665226 24716235638)⟩)
                    (.row ⟨63297436705, 65259754745, (.direct 0 100569026), (.chord .universal 10180665226 24716235638)⟩))
                  (.row ⟨61266886282, 65259754745, (.direct 0 100569026), (.chord .universal 24716235638 43500686443)⟩)))))
          (.cut 1 (1507/40000)
            (.row ⟨47103074779, 56969892572, (.direct 30541785600 31283324074), (.chord .universal 10180665226 43500686443)⟩)
            (.cut 3 (1/8)
              (.cut 0 (9/68)
                (.cut 1 (3507/80000)
                  (.row ⟨56969892571, 61266886283, (.direct 10180561190 10517711421), (.chord .universal 10180665226 43500686443)⟩)
                  (.cut 3 (1/16)
                    (.row ⟨61266886282, 65259754745, (.direct 3393509060 3671404082), (.chord .universal 10180665226 43500686443)⟩)
                    (.row ⟨61266886282, 65259754745, (.direct 10180561190 10566640482), (.chord (.secant 1587781146132 285299236814 3847054576 21443477698) 10180665226 43500686443)⟩)))
                (.cut 1 (3507/80000)
                  (.cut 3 (1/16)
                    (.row ⟨56969892571, 61266886283, (.direct 3393509060 3884458745), (.chord .universal 10180665226 43500686443)⟩)
                    (.row ⟨56969892571, 61266886283, (.direct 10180561190 10858791960), (.variance 855366514958)⟩))
                  (.cut 2 (7/32)
                    (.cut 3 (1/16)
                      (.cut 3 (1/32)
                        (.row ⟨61266886282, 65259754745, (.direct 1131165907 1531006499), (.chord .universal 10180665226 24716235638)⟩)
                        (.row ⟨61266886282, 65259754745, (.direct 3393509060 3957240581), (.chord (.secant 1114455332465 69123399546 8159909794 14462224294) 10180665226 24716235638)⟩))
                      (.row ⟨61266886282, 65259754745, (.direct 10180561190 10957890912), (.chord (.secant 1498353075288 238843078484 1276131740 40436416747) 10180665226 24716235638)⟩))
                    (.row ⟨61266886282, 65259754745, (.direct 10180561190 10957890912), (.chord .universal 24716235638 43500686443)⟩))))
              (.row ⟨56969892571, 65259754745, (.direct 30541785600 31533528939), (.variance 651562574406)⟩)))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk000
