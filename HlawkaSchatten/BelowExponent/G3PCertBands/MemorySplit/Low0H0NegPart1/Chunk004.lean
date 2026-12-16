/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk004

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((HlawkaSchatten.BelowExponent.G3P.Low0H0NegPart1Box).lowerChild 0 (9/34)).lowerChild 2 (1/16)).upperChild 1 (507/20000)

def tree : CertTree :=
(.cut 1 (1507/40000)
          (.cut 3 (0)
            (.cut 1 (2521/80000)
              (.cut 2 (1/32)
                (.row ⟨47103074779, 52289153047, (.direct 0 47665527), (.chord .universal 0 1131185174)⟩)
                (.row ⟨47103074779, 52289153047, (.direct 0 47665527), (.chord .universal 1131185174 3393555298)⟩))
              (.cut 1 (1107/32000)
                (.row ⟨52289153046, 54683802193, (.direct 0 55398385), (.chord .universal 0 3393555298)⟩)
                (.row ⟨54683802192, 56969892572, (.direct 0 63578292), (.chord .universal 0 3393555298)⟩)))
            (.cut 3 (1/8)
              (.cut 1 (2521/80000)
                (.cut 2 (1/32)
                  (.row ⟨47103074779, 52289153047, (.direct 10180561190 10663438683), (.chord .universal 0 1131185174)⟩)
                  (.cut 3 (1/16)
                    (.cut 1 (4549/160000)
                      (.row ⟨47103074779, 49769341342, (.direct 3393509060 3706645965), (.chord .universal 1131185174 3393555298)⟩)
                      (.row ⟨49769341341, 52289153047, (.direct 3393509060 3741740730), (.chord .universal 1131185174 3393555298)⟩))
                    (.row ⟨47103074779, 52289153047, (.direct 10180561190 10663438683), (.variance 868750156237)⟩)))
                (.cut 3 (1/16)
                  (.cut 1 (1107/32000)
                    (.cut 2 (1/32)
                      (.row ⟨52289153046, 54683802193, (.direct 3393509060 3777068014), (.chord .universal 0 1131185174)⟩)
                      (.row ⟨52289153046, 54683802193, (.direct 3393509060 3777068014), (.chord .universal 1131185174 3393555298)⟩))
                    (.cut 2 (1/32)
                      (.row ⟨54683802192, 56969892572, (.direct 3393509060 3812629189), (.chord .universal 0 1131185174)⟩)
                      (.row ⟨54683802192, 56969892572, (.direct 3393509060 3812629189), (.chord .universal 1131185174 3393555298)⟩)))
                  (.row ⟨52289153046, 56969892572, (.direct 10180561190 10760644968), (.variance 868750156237)⟩)))
              (.row ⟨47103074779, 56969892572, (.direct 30541785600 31283324074), (.variance 651562574406)⟩)))
          (.cut 3 (0)
            (.cut 1 (3507/80000)
              (.row ⟨56969892571, 61266886283, (.direct 0 81236760), (.chord .universal 0 3393555298)⟩)
              (.row ⟨61266886282, 65259754745, (.direct 0 100569026), (.chord .universal 0 3393555298)⟩))
            (.cut 3 (1/8)
              (.cut 1 (3507/80000)
                (.cut 3 (1/16)
                  (.cut 1 (6521/160000)
                    (.cut 2 (1/32)
                      (.row ⟨56969892571, 59160666715, (.direct 3393509060 3848425635), (.chord .universal 0 1131185174)⟩)
                      (.row ⟨56969892571, 59160666715, (.direct 3393509060 3848425635), (.chord .universal 1131185174 3393555298)⟩))
                    (.cut 0 (9/68)
                      (.row ⟨59160666714, 61266886283, (.direct 3393509060 3635948611), (.chord .universal 0 3393555298)⟩)
                      (.row ⟨59160666714, 61266886283, (.direct 3393509060 3884458745), (.chord .universal 0 3393555298)⟩)))
                  (.row ⟨56969892571, 61266886283, (.direct 10180561190 10858791960), (.variance 868750156237)⟩))
                (.cut 3 (1/16)
                  (.cut 1 (7507/160000)
                    (.cut 0 (9/68)
                      (.row ⟨61266886282, 63297436706, (.direct 3393509060 3653632506), (.chord .universal 0 3393555298)⟩)
                      (.row ⟨61266886282, 63297436706, (.direct 3393509060 3920729922), (.chord .universal 0 3393555298)⟩))
                    (.row ⟨63297436705, 65259754745, (.direct 3393509060 3957240581), (.chord .universal 0 3393555298)⟩))
                  (.row ⟨61266886282, 65259754745, (.direct 10180561190 10957890912), (.variance 868750156237)⟩)))
              (.row ⟨56969892571, 65259754745, (.direct 30541785600 31533528939), (.variance 651562574406)⟩))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box false = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk004
