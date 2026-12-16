/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk017

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).upperChild 1 (507/20000)).upperChild 2 (1/16)).lowerChild 3 (0)).upperChild 1 (1507/40000)).lowerChild 1 (3507/80000)

def tree : CertTree :=
(.cut 0 (27/68)
                (.cut 1 (6521/160000)
                  (.cut 2 (3/32)
                    (.row ⟨56969892571, 59160666715, (.direct 0 137277922), (.chord .universal 3393555298 6452870597)⟩)
                    (.row ⟨56969892571, 59160666715, (.direct 0 137277922), (.chord .universal 6452870597 10180665226)⟩))
                  (.cut 2 (3/32)
                    (.row ⟨59160666714, 61266886283, (.direct 0 154472301), (.chord .universal 3393555298 6452870597)⟩)
                    (.row ⟨59160666714, 61266886283, (.direct 0 154472301), (.chord .universal 6452870597 10180665226)⟩)))
                (.cut 1 (6521/160000)
                  (.cut 2 (3/32)
                    (.cut 1 (12549/320000)
                      (.row ⟨56969892571, 58076471560, (.direct 0 203497170), (.chord .universal 3393555298 6452870597)⟩)
                      (.row ⟨58076471559, 59160666715, (.direct 0 216582766), (.chord .universal 3393555298 6452870597)⟩))
                    (.cut 3 (-1/8)
                      (.row ⟨56969892571, 59160666715, (.direct 10180561190 8628362067), (.variance 680409179927)⟩)
                      (.cut 1 (12549/320000)
                        (.row ⟨56969892571, 58076471560, (.direct 0 203497170), (.chord .universal 6452870597 10180665226)⟩)
                        (.row ⟨58076471559, 59160666715, (.direct 0 216582766), (.chord .universal 6452870597 10180665226)⟩))))
                  (.cut 2 (3/32)
                    (.cut 3 (-1/8)
                      (.row ⟨59160666714, 61266886283, (.direct 10180561190 8512352174), (.variance 682825259921)⟩)
                      (.cut 1 (2707/64000)
                        (.row ⟨59160666714, 60223752207, (.direct 0 229988204), (.chord .universal 3393555298 6452870597)⟩)
                        (.row ⟨60223752206, 61266886283, (.direct 0 243710262), (.chord .universal 3393555298 6452870597)⟩)))
                    (.cut 3 (-1/8)
                      (.row ⟨59160666714, 61266886283, (.direct 10180561190 8512352174), (.variance 682825259921)⟩)
                      (.cut 0 (63/136)
                        (.row ⟨59160666714, 61266886283, (.direct 0 197223545), (.chord .universal 6452870597 10180665226)⟩)
                        (.cut 1 (2707/64000)
                          (.row ⟨59160666714, 60223752207, (.direct 0 229988204), (.chord .universal 6452870597 10180665226)⟩)
                          (.row ⟨60223752206, 61266886283, (.direct 0 243710262), (.chord .universal 6452870597 10180665226)⟩)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk017
