/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk000

open HlawkaSchatten.BelowExponent.G3P

def box : Box := ((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).lowerChild 3 (3/4)).lowerChild 3 (-1/4)

def tree : CertTree :=
(.cut 3 (-2)
        (.cut 2 (1/2)
          (.cut 2 (1/8)
            (.cut 1 (507/20000)
              (.cut 1 (521/40000)
                (.cut 1 (549/80000)
                  (.cut 1 (121/32000)
                    (.cut 3 (-5)
                      (.row ⟨8409823756, 18897520425, (.direct 3523554676644 3516864329405), (.variance 141013754694)⟩)
                      (.row ⟨8409823756, 18897520425, (.direct 824633666698 822671288991), (.variance 206287961510)⟩))
                    (.row ⟨18897520424, 25156566546, (.direct 824633666698 821065678185), (.variance 206393518026)⟩))
                  (.row ⟨25156566545, 34216307999, (.direct 824633666698 817843018945), (.variance 206606171193)⟩))
                (.cut 3 (-5)
                  (.row ⟨34216307998, 47103074780, (.direct 3523554676644 3478143515952), (.variance 141423150911)⟩)
                  (.row ⟨34216307998, 47103074780, (.direct 824633666698 811351621389), (.variance 207037745916)⟩)))
              (.cut 3 (-5)
                (.row ⟨47103074779, 65259754745, (.direct 3523554676644 3433043447528), (.variance 141907307166)⟩)
                (.row ⟨47103074779, 65259754745, (.direct 824633666698 798181856418), (.variance 207926865306)⟩)))
            (.cut 1 (507/20000)
              (.row ⟨8409823756, 47103074780, (.direct 824633666698 811351621389), (.variance 207037745916)⟩)
              (.row ⟨47103074779, 65259754745, (.direct 824633666698 798181856418), (.variance 207926865306)⟩)))
          (.row ⟨8409823756, 65259754745, (.direct 824633666698 798181856418), (.variance 207926865306)⟩))
        (.cut 2 (1/2)
          (.cut 2 (1/8)
            (.cut 1 (507/20000)
              (.cut 1 (521/40000)
                (.cut 1 (549/80000)
                  (.cut 1 (121/32000)
                    (.row ⟨8409823756, 18897520425, (.direct 30541785600 30299628958), (.variance 489692461764)⟩)
                    (.row ⟨18897520424, 25156566546, (.direct 30541785600 30101981857), (.variance 490532381042)⟩))
                  (.row ⟨25156566545, 34216307999, (.direct 30541785600 29706294046), (.variance 492234996193)⟩))
                (.row ⟨34216307998, 47103074780, (.direct 30541785600 28913414361), (.variance 495734450217)⟩))
              (.row ⟨47103074779, 65259754745, (.direct 30541785600 27322241195), (.variance 503137178684)⟩))
            (.row ⟨8409823756, 65259754745, (.direct 30541785600 27322241195), (.variance 503137178684)⟩))
          (.row ⟨8409823756, 65259754745, (.direct 30541785600 27322241195), (.chord .universal 91625974997 274877906944)⟩)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk000
