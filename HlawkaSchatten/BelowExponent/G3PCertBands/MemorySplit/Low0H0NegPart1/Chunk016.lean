/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk016

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).upperChild 1 (507/20000)).upperChild 2 (1/16)).lowerChild 3 (0)).lowerChild 1 (1507/40000)

def tree : CertTree :=
(.cut 1 (2521/80000)
              (.cut 1 (4549/160000)
                (.cut 0 (27/68)
                  (.row ⟨47103074779, 49769341342, (.direct 0 76806638), (.chord .universal 3393555298 10180665226)⟩)
                  (.row ⟨47103074779, 49769341342, (.direct 0 121177490), (.chord .universal 3393555298 10180665226)⟩))
                (.cut 0 (27/68)
                  (.row ⟨49769341341, 52289153047, (.direct 0 90636354), (.chord .universal 3393555298 10180665226)⟩)
                  (.cut 2 (3/32)
                    (.row ⟨49769341341, 52289153047, (.direct 0 142996572), (.chord .universal 3393555298 6452870597)⟩)
                    (.row ⟨49769341341, 52289153047, (.direct 0 142996572), (.chord .universal 6452870597 10180665226)⟩))))
              (.cut 1 (1107/32000)
                (.cut 2 (3/32)
                  (.cut 0 (27/68)
                    (.row ⟨52289153046, 54683802193, (.direct 0 105340441), (.chord .universal 3393555298 6452870597)⟩)
                    (.row ⟨52289153046, 54683802193, (.direct 0 166195144), (.chord .universal 3393555298 6452870597)⟩))
                  (.cut 0 (27/68)
                    (.row ⟨52289153046, 54683802193, (.direct 0 105340441), (.chord .universal 6452870597 10180665226)⟩)
                    (.row ⟨52289153046, 54683802193, (.direct 0 166195144), (.chord .universal 6452870597 10180665226)⟩)))
                (.cut 0 (27/68)
                  (.cut 2 (3/32)
                    (.row ⟨54683802192, 56969892572, (.direct 0 120894594), (.chord .universal 3393555298 6452870597)⟩)
                    (.row ⟨54683802192, 56969892572, (.direct 0 120894594), (.chord .universal 6452870597 10180665226)⟩))
                  (.cut 2 (3/32)
                    (.cut 1 (11563/320000)
                      (.row ⟨54683802192, 55839522770, (.direct 0 178299533), (.chord .universal 3393555298 6452870597)⟩)
                      (.row ⟨55839522769, 56969892572, (.direct 0 190734862), (.chord .universal 3393555298 6452870597)⟩))
                    (.cut 3 (-1/8)
                      (.row ⟨54683802192, 56969892572, (.direct 10180561190 8744583468), (.variance 678029452719)⟩)
                      (.row ⟨54683802192, 56969892572, (.direct 0 190734862), (.chord .universal 6452870597 10180665226)⟩))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk016
