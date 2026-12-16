/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Data
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Chunk000
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Chunk001
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Chunk002
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Chunk003
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Chunk004
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Chunk005
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Chunk006
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart2.Chunk007

/-! Complete original certificate, assembled from all unchanged subtree checks. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P

theorem Low0H0NegPart2Tree_split_eq : Low0H0NegPart2Tree =
  (.cut 2 (5/16) (.cut 0 (9/34) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk000.tree (.cut 2 (7/32) (.cut 1 (507/20000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk001.tree (.cut 3 (0) (.cut 1 (1507/40000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk002.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk003.tree) (.cut 1 (1507/40000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk004.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk005.tree))) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk006.tree)) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk007.tree) := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem Low0H0NegPart2_ok : Low0H0NegPart2Tree.ok Low0H0NegPart2Box false = true := by
  rw [Low0H0NegPart2Tree_split_eq]
  exact (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk000.checked
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk001.checked
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk002.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk003.checked)
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk004.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk005.checked)))
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk006.checked))
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart2.Chunk007.checked)

end HlawkaSchatten.BelowExponent.G3P
