/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Data
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk000
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk001
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk002
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk003
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk004
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk005
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk006
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk007
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk008
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk009
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk010
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk011
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk012
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk013
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk014
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk015
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk016
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0Pos.Chunk017

/-! Complete original certificate, assembled from all unchanged subtree checks. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P

theorem Low0H0PosTree_split_eq : Low0H0PosTree =
  (.cut 3 (3/4) (.cut 3 (-1/4) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk000.tree (.cut 3 (1/4) (.cut 2 (1/2) (.cut 2 (1/8) (.cut 2 (1/16) (.cut 1 (507/20000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk001.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk002.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk003.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk004.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk005.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk006.tree)) (.cut 3 (2) (.cut 3 (5/4) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk007.tree (.cut 2 (1/2) (.cut 2 (1/8) (.cut 0 (9/34) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk008.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk009.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk010.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk011.tree)) (.cut 2 (1/2) (.cut 2 (1/8) (.cut 0 (9/34) (.cut 0 (9/68) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk012.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk013.tree) (.cut 0 (27/68) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk014.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk015.tree)) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk016.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk017.tree))) := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem Low0H0Pos_ok : Low0H0PosTree.ok Low0H0PosBox true = true := by
  rw [Low0H0PosTree_split_eq]
  exact (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk000.checked
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk001.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk002.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk003.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk004.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk005.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk006.checked))
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk007.checked
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk008.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk009.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk010.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk011.checked))
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk012.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk013.checked)
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk014.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk015.checked))
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk016.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0Pos.Chunk017.checked)))

end HlawkaSchatten.BelowExponent.G3P
