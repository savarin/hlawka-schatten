/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.G3HeadDataCore

/-! One exact original head-band case; every angle and guard remains included. -/

public section
namespace HlawkaSchatten.BelowExponent.G3HeadData.MemorySplit.Band3.U0J11

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checked : headPairOK 3 false (11 : Fin 12) := by
  decide +kernel

end HlawkaSchatten.BelowExponent.G3HeadData.MemorySplit.Band3.U0J11
