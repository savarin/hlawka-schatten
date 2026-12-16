/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk015

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).upperChild 1 (507/20000)).lowerChild 2 (1/16)).upperChild 1 (1507/40000)

def tree : CertTree :=
(.cut 3 (0)
            (.cut 1 (3507/80000)
              (.cut 1 (6521/160000)
                (.row ⟨56969892571, 59160666715, (.direct 0 216582766), (.chord .universal 0 3393555298)⟩)
                (.row ⟨59160666714, 61266886283, (.direct 0 243710262), (.chord .universal 0 3393555298)⟩))
              (.row ⟨61266886282, 65259754745, (.direct 0 301707057), (.chord .universal 0 3393555298)⟩))
            (.cut 3 (1/8)
              (.cut 1 (3507/80000)
                (.cut 3 (1/16)
                  (.cut 3 (1/32)
                    (.cut 1 (6521/160000)
                      (.cut 0 (27/68)
                        (.row ⟨56969892571, 59160666715, (.direct 1131165907 1623510715), (.chord .universal 0 3393555298)⟩)
                        (.row ⟨56969892571, 59160666715, (.direct 1131165907 1801805110), (.chord .universal 0 3393555298)⟩))
                      (.row ⟨59160666714, 61266886283, (.direct 1131165907 1858308293), (.chord .universal 0 3393555298)⟩))
                    (.row ⟨56969892571, 61266886283, (.direct 3393509060 4399415268), (.variance 1090091320954)⟩))
                  (.row ⟨56969892571, 61266886283, (.direct 10180561190 11552922688), (.variance 842660722577)⟩))
                (.cut 3 (1/16)
                  (.cut 3 (1/32)
                    (.cut 1 (7507/160000)
                      (.row ⟨61266886282, 63297436706, (.direct 1131165907 1915634110), (.chord .universal 0 3393555298)⟩)
                      (.row ⟨63297436705, 65259754745, (.direct 1131165907 1973784382), (.chord .universal 0 3393555298)⟩))
                    (.row ⟨61266886282, 65259754745, (.direct 3393509060 4552265096), (.variance 1079956285248)⟩))
                  (.row ⟨61266886282, 65259754745, (.direct 10180561190 11756018906), (.variance 838552256716)⟩)))
              (.row ⟨56969892571, 65259754745, (.direct 30541785600 32536707074), (.variance 642177709905)⟩)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk015
