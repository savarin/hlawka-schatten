/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk020

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).upperChild 1 (507/20000)).upperChild 2 (1/16)).upperChild 3 (0)).lowerChild 1 (1507/40000)).upperChild 2 (3/32)

def tree : CertTree :=
(.cut 3 (1/8)
                (.cut 1 (2521/80000)
                  (.cut 3 (1/16)
                    (.cut 1 (4549/160000)
                      (.row ⟨47103074779, 49769341342, (.direct 3393509060 4029817685), (.chord .universal 6452870597 10180665226)⟩)
                      (.cut 0 (27/68)
                        (.row ⟨49769341341, 52289153047, (.direct 3393509060 3920499881), (.chord .universal 6452870597 10180665226)⟩)
                        (.row ⟨49769341341, 52289153047, (.direct 3393509060 4102319267), (.chord .universal 6452870597 10180665226)⟩)))
                    (.row ⟨47103074779, 52289153047, (.direct 10180561190 11154417459), (.variance 851007792582)⟩))
                  (.cut 3 (1/16)
                    (.cut 0 (27/68)
                      (.cut 1 (1107/32000)
                        (.row ⟨52289153046, 54683802193, (.direct 3393509060 3974454063), (.chord .universal 6452870597 10180665226)⟩)
                        (.row ⟨54683802192, 56969892572, (.direct 3393509060 4028850651), (.chord .universal 6452870597 10180665226)⟩))
                      (.cut 1 (1107/32000)
                        (.cut 3 (1/32)
                          (.row ⟨52289153046, 54683802193, (.direct 1131165907 1691259898), (.chord .universal 6452870597 10180665226)⟩)
                          (.row ⟨52289153046, 54683802193, (.direct 3393509060 4175526439), (.chord (.secant 1074006320751 55107459144 26788741548 40616016122) 6452870597 10180665226)⟩))
                        (.cut 3 (1/32)
                          (.cut 3 (1/64)
                            (.row ⟨54683802192, 56969892572, (.direct 377054043 826186697), (.chord (.secant 745292890211 10009076049 84049794798 2844151012) 6452870597 10180665226)⟩)
                            (.row ⟨54683802192, 56969892572, (.direct 1131165907 1746122846), (.chord (.secant 851792488949 1760163827 51912876057 18151420552) 6452870597 10180665226)⟩))
                          (.row ⟨54683802192, 56969892572, (.direct 3393509060 4249442557), (.chord (.secant 1080107072275 57157881856 25890141655 41675431499) 6452870597 10180665226)⟩))))
                    (.row ⟨52289153046, 56969892572, (.direct 10180561190 11352399012), (.variance 846812259322)⟩)))
                (.row ⟨47103074779, 56969892572, (.direct 30541785600 32031195657), (.variance 645236109500)⟩))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk020
