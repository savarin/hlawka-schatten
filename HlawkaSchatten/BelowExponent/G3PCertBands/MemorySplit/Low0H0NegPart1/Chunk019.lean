/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk019

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((((((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).upperChild 0 (9/34)).upperChild 1 (507/20000)).upperChild 2 (1/16)).upperChild 3 (0)).lowerChild 1 (1507/40000)).lowerChild 2 (3/32)

def tree : CertTree :=
(.cut 3 (1/8)
                (.cut 1 (2521/80000)
                  (.cut 3 (1/16)
                    (.cut 1 (4549/160000)
                      (.cut 0 (27/68)
                        (.row ⟨47103074779, 49769341342, (.direct 3393509060 3866985726), (.chord .universal 3393555298 6452870597)⟩)
                        (.cut 3 (1/32)
                          (.row ⟨47103074779, 49769341342, (.direct 1131165907 1583986101), (.chord .universal 3393555298 6452870597)⟩)
                          (.row ⟨47103074779, 49769341342, (.direct 3393509060 4029817685), (.variance 1089907234663)⟩)))
                      (.cut 0 (27/68)
                        (.row ⟨49769341341, 52289153047, (.direct 3393509060 3920499881), (.chord .universal 3393555298 6452870597)⟩)
                        (.cut 3 (1/32)
                          (.row ⟨49769341341, 52289153047, (.direct 1131165907 1637214775), (.chord .universal 3393555298 6452870597)⟩)
                          (.row ⟨49769341341, 52289153047, (.direct 3393509060 4102319267), (.variance 1082385770981)⟩))))
                    (.row ⟨47103074779, 52289153047, (.direct 10180561190 11154417459), (.variance 851007792582)⟩))
                  (.cut 3 (1/16)
                    (.cut 1 (1107/32000)
                      (.cut 0 (27/68)
                        (.cut 3 (1/32)
                          (.row ⟨52289153046, 54683802193, (.direct 1131165907 1543543832), (.chord .universal 3393555298 6452870597)⟩)
                          (.row ⟨52289153046, 54683802193, (.direct 3393509060 3974454063), (.chord (.secant 1437689210444 208558470615 554861440 58597091244) 3393555298 6452870597)⟩))
                        (.cut 3 (1/32)
                          (.cut 3 (1/64)
                            (.row ⟨52289153046, 54683802193, (.direct 377054043 784049724), (.chord .universal 3393555298 6452870597)⟩)
                            (.row ⟨52289153046, 54683802193, (.direct 1131165907 1691259898), (.chord (.secant 992051581947 30035175676 39917746686 27391996539) 3393555298 6452870597)⟩))
                          (.row ⟨52289153046, 54683802193, (.direct 3393509060 4175526439), (.variance 1075015648152)⟩)))
                      (.cut 0 (27/68)
                        (.cut 3 (1/32)
                          (.row ⟨54683802192, 56969892572, (.direct 1131165907 1583278163), (.chord .universal 3393555298 6452870597)⟩)
                          (.row ⟨54683802192, 56969892572, (.direct 3393509060 4028850651), (.chord (.secant 1445332015538 212315269892 375368577 59673690435) 3393555298 6452870597)⟩))
                        (.cut 3 (1/32)
                          (.cut 3 (1/64)
                            (.cut 3 (1/128)
                              (.row ⟨54683802192, 56969892572, (.direct 125684261 467601458), (.chord (.secant 753472411721 8397541325 78867208712 4487210739) 3393555298 6452870597)⟩)
                              (.row ⟨54683802192, 56969892572, (.direct 377054043 826186697), (.chord (.secant 833166836105 282683117 57369034507 14654503735) 3393555298 6452870597)⟩))
                            (.row ⟨54683802192, 56969892572, (.direct 1131165907 1746122846), (.chord (.secant 1001240782302 32597215901 38507693026 28637455918) 3393555298 6452870597)⟩))
                          (.row ⟨54683802192, 56969892572, (.direct 3393509060 4249442557), (.variance 1067791541667)⟩))))
                    (.row ⟨52289153046, 56969892572, (.direct 10180561190 11352399012), (.variance 846812259322)⟩)))
                (.row ⟨47103074779, 56969892572, (.direct 30541785600 32031195657), (.variance 645236109500)⟩))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk019
