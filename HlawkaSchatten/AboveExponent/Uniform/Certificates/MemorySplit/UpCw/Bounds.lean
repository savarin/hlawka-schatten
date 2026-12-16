/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.MemorySplit.UpCw.Data
/-! The original complete Fin54 lower bounds, with unchanged proof. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpCw
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem coefficient_bounds : ∀ i : Fin 54,
    ((251703743881244850430610009258320885781083277633952477717589948994416289543108169750824853243603 / 15258789062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) ≤ coefficient i := by decide +kernel
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpCw
