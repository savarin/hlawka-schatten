/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data

/-! One unchanged certificate subtree, checked at its exact original box. -/

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk006

open HlawkaSchatten.BelowExponent.G3P

def box : Box := (((HlawkaSchatten.BelowExponent.G3P.Low0H0PosBox).lowerChild 3 (3/4)).upperChild 3 (-1/4)).upperChild 3 (1/4)

def tree : CertTree :=
(.cut 2 (1/2)
          (.cut 2 (1/8)
            (.cut 1 (507/20000)
              (.cut 1 (521/40000)
                (.cut 1 (549/80000)
                  (.cut 1 (121/32000)
                    (.cut 3 (1/2)
                      (.row ⟨8409823756, 18897520425, (.direct 91625662891 91771650245), (.variance 488671898726)⟩)
                      (.cut 1 (717/320000)
                        (.row ⟨8409823756, 14699990036, (.direct 174227225485 174282130470), (.variance 366503899985)⟩)
                        (.row ⟨14699990035, 18897520425, (.direct 174227225485 174319787941), (.variance 366503899985)⟩)))
                    (.row ⟨18897520424, 25156566546, (.direct 174227225485 174395286574), (.variance 488671898726)⟩))
                  (.row ⟨25156566545, 34216307999, (.direct 174227225485 174547022778), (.variance 488671898726)⟩))
                (.cut 3 (1/2)
                  (.row ⟨34216307998, 47103074780, (.direct 91625662891 92614939344), (.variance 488671898726)⟩)
                  (.row ⟨34216307998, 47103074780, (.direct 174227225485 174853484795), (.variance 366503899985)⟩)))
              (.cut 3 (1/2)
                (.row ⟨47103074779, 65259754745, (.direct 91625662891 93605150128), (.variance 488671898726)⟩)
                (.row ⟨47103074779, 65259754745, (.direct 174227225485 175478644765), (.variance 366503899985)⟩)))
            (.row ⟨8409823756, 65259754745, (.direct 174227225485 175478644765), (.variance 488671898726)⟩))
          (.row ⟨8409823756, 65259754745, (.direct 174227225485 175478644765), (.chord .universal 91625974997 274877906944)⟩))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : tree.ok box true = true := by decide +kernel

end HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk006
