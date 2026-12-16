/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk014

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).upperChild 1 (507/20000)).lowerChild 2 (1/16)).lowerChild 1 (1507/40000)

def tree : CertTree :=
(.cut 3 (0)
            (.cut 1 (2521/80000)
              (.cut 1 (4549/160000)
                (.cut 2 (1/32)
                  (.row ⟨47103074779, 49769341342, (.direct 0 121177490), (.chord .universal 0 1131185174)⟩)
                  (.row ⟨47103074779, 49769341342, (.direct 0 121177490), (.chord .universal 1131185174 3393555298)⟩))
                (.cut 0 (27/68)
                  (.row ⟨49769341341, 52289153047, (.direct 0 90636354), (.chord .universal 0 3393555298)⟩)
                  (.row ⟨49769341341, 52289153047, (.direct 0 142996572), (.chord .universal 0 3393555298)⟩)))
              (.cut 1 (1107/32000)
                (.row ⟨52289153046, 54683802193, (.direct 0 166195144), (.chord .universal 0 3393555298)⟩)
                (.row ⟨54683802192, 56969892572, (.direct 0 190734862), (.chord .universal 0 3393555298)⟩)))
            (.cut 3 (1/8)
              (.cut 1 (2521/80000)
                (.cut 3 (1/16)
                  (.cut 1 (4549/160000)
                    (.cut 2 (1/32)
                      (.row ⟨47103074779, 49769341342, (.direct 3393509060 4029817685), (.chord .universal 0 1131185174)⟩)
                      (.cut 3 (1/32)
                        (.row ⟨47103074779, 49769341342, (.direct 1131165907 1583986101), (.chord .universal 1131185174 3393555298)⟩)
                        (.row ⟨47103074779, 49769341342, (.direct 3393509060 4029817685), (.variance 1111169850936)⟩)))
                    (.cut 3 (1/32)
                      (.cut 2 (1/32)
                        (.row ⟨49769341341, 52289153047, (.direct 1131165907 1637214775), (.chord .universal 0 1131185174)⟩)
                        (.row ⟨49769341341, 52289153047, (.direct 1131165907 1637214775), (.chord .universal 1131185174 3393555298)⟩))
                      (.row ⟨49769341341, 52289153047, (.direct 3393509060 4102319267), (.variance 1105795098426)⟩)))
                  (.row ⟨47103074779, 52289153047, (.direct 10180561190 11154417459), (.variance 851007792582)⟩))
                (.cut 3 (1/16)
                  (.cut 1 (1107/32000)
                    (.cut 3 (1/32)
                      (.cut 0 (27/68)
                        (.row ⟨52289153046, 54683802193, (.direct 1131165907 1543543832), (.chord .universal 0 3393555298)⟩)
                        (.row ⟨52289153046, 54683802193, (.direct 1131165907 1691259898), (.chord .universal 0 3393555298)⟩))
                      (.row ⟨52289153046, 54683802193, (.direct 3393509060 4175526439), (.variance 1100491546013)⟩))
                    (.cut 3 (1/32)
                      (.cut 0 (27/68)
                        (.row ⟨54683802192, 56969892572, (.direct 1131165907 1583278163), (.chord .universal 0 3393555298)⟩)
                        (.row ⟨54683802192, 56969892572, (.direct 1131165907 1746122846), (.chord .universal 0 3393555298)⟩))
                      (.row ⟨54683802192, 56969892572, (.direct 3393509060 4249442557), (.variance 1095257499443)⟩)))
                  (.row ⟨52289153046, 56969892572, (.direct 10180561190 11352399012), (.variance 846812259322)⟩)))
              (.row ⟨47103074779, 56969892572, (.direct 30541785600 32031195657), (.variance 645236109500)⟩)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk014
