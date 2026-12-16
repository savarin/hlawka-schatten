/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.MemorySplit.UpCw.Data
/-! One exact final coefficient identity block; the last checks the entire tail. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpCw
open PolynomialBernstein PolynomialCoefficientArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem identity_block1 :
    (checkedCoefficients.drop 18).take 18 =
      ((bernsteinCoefficientsFrom 53 0 (List.ofFn coefficient)).drop 18).take 18 := by decide +kernel
end HlawkaSchatten.AboveExponent.Uniform.Certificates.Main.UpCw
