/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Data
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk000
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk001
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk002
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk003
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk004
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk005
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk006
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk007
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk008
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk009
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk010
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk011
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk012
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk013
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk014
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk015
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk016
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk017
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk018
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk019
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk020
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk021
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk022
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk023
public import HlawkaSchatten.BelowExponent.G3PCertBands.MemorySplit.Low0H0NegPart1.Chunk024

/-! Complete original certificate, assembled from all unchanged subtree checks. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false

@[expose] public section
namespace HlawkaSchatten.BelowExponent.G3P

theorem Low0H0NegPart1Tree_split_eq : Low0H0NegPart1Tree =
  (.cut 0 (9/34) (.cut 2 (1/16) (.cut 1 (507/20000) (.cut 2 (1/32) (.cut 1 (521/40000) (.cut 1 (549/80000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk000.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk001.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk002.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk003.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk004.tree) (.cut 1 (507/20000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk005.tree (.cut 3 (0) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk006.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk007.tree))) (.cut 1 (507/20000) (.cut 2 (1/16) (.cut 1 (521/40000) (.cut 2 (1/32) (.cut 1 (549/80000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk008.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk009.tree) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk010.tree) (.cut 2 (1/32) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk011.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk012.tree)) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk013.tree) (.cut 2 (1/16) (.cut 1 (1507/40000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk014.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk015.tree) (.cut 3 (0) (.cut 1 (1507/40000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk016.tree (.cut 1 (3507/80000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk017.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk018.tree)) (.cut 1 (1507/40000) (.cut 2 (3/32) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk019.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk020.tree) (.cut 3 (1/8) (.cut 1 (3507/80000) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk021.tree (.cut 3 (1/16) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk022.tree HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk023.tree)) HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk024.tree)))))) := by rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem Low0H0NegPart1_ok : Low0H0NegPart1Tree.ok Low0H0NegPart1Box false = true := by
  rw [Low0H0NegPart1Tree_split_eq]
  exact (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk000.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk001.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk002.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk003.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk004.checked)
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk005.checked
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk006.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk007.checked)))
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk008.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk009.checked)
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk010.checked)
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk011.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk012.checked))
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk013.checked)
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk014.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk015.checked)
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk016.checked
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk017.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk018.checked))
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk019.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk020.checked)
  (CertTree.cut_ok
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk021.checked
  (CertTree.cut_ok
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk022.checked
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk023.checked))
  HlawkaSchatten.BelowExponent.G3P.MemorySplit.Low0H0NegPart1.Chunk024.checked))))))

end HlawkaSchatten.BelowExponent.G3P
