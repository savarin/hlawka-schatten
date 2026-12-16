/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
/-! Literal reviewed quadratic witnesses; SAME original variable and unchanged pair inputs. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Data.PairSplit
inductive CaseTag where
  | upQ
  | loQ
  | upV
  | loV
  | upA
  deriving DecidableEq
def wCoefficients : CaseTag → List ℚ
  | .upQ => [(1 / 25), (-9 / 200), (2 / 125)]
  | .loQ => [(1 / 20), (-1 / 100)]
  | .upV => [(24 / 125), (-1 / 8), (7 / 200)]
  | .loV => [(219 / 1000), (-13 / 500), (-1 / 1000)]
  | .upA => [(41 / 200), (-16 / 125), (33 / 1000)]
def a1Coefficients : CaseTag → List ℚ
  | .upQ => MainRows.upPairQA1
  | .loQ => MainRows.loPairQA1
  | .upV => MainRows.upPairVA1
  | .loV => MainRows.loPairVA1
  | .upA => MainRows.upPairAA1
def a2Coefficients : CaseTag → List ℚ
  | .upQ => MainRows.upPairQA2
  | .loQ => MainRows.loPairQA2
  | .upV => MainRows.upPairVA2
  | .loV => MainRows.loPairVA2
  | .upA => MainRows.upPairAA2
def eCoefficients : CaseTag → List ℚ
  | .upQ => MainRows.upPairQE
  | .loQ => MainRows.loPairQE
  | .upV => MainRows.upPairVE
  | .loV => MainRows.loPairVE
  | .upA => MainRows.upPairAE
def vCoefficients : CaseTag → List ℚ
  | .upQ => MainRows.upV
  | .loQ => MainRows.loV
  | .upV => MainRows.upV
  | .loV => MainRows.loV
  | .upA => MainRows.upV
def zCoefficients : CaseTag → List ℚ
  | .upQ => MainRows.upZ
  | .loQ => MainRows.loZ
  | .upV => MainRows.upZ
  | .loV => MainRows.loZ
  | .upA => MainRows.upZ
def bCoefficients : CaseTag → List ℚ
  | .upQ => Data.lowerCoefficients .upBQ
  | .loQ => Data.lowerCoefficients .loBQ
  | .upV => Data.lowerCoefficients .upBV
  | .loV => Data.lowerCoefficients .loBV
  | .upA => Data.lowerCoefficients .upBA
def endpoint : CaseTag → ℚ
  | .upQ => (3 / 10)
  | .loQ => (3 / 10)
  | .upV => (17 / 25)
  | .loV => (17 / 25)
  | .upA => (7 / 10)
def firstCoefficients (c : CaseTag) : List ℚ :=
  subtractCoefficients (multiplyCoefficients (wCoefficients c) (eCoefficients c)) (a1Coefficients c)
def secondCoefficients (c : CaseTag) : List ℚ :=
  subtractCoefficients (scaleCoefficients 4 (multiplyCoefficients (vCoefficients c) (a2Coefficients c)))
    (scaleCoefficients (endpoint c) (multiplyCoefficients
      (multiplyCoefficients (zCoefficients c) (bCoefficients c))
      (multiplyCoefficients (wCoefficients c) (wCoefficients c))))
inductive SignTag where
  | upQA1Full
  | upQFirst
  | upQSecond
  | loQA1Full
  | loQFirst
  | loQSecond
  | upVA1Full
  | upVFirst
  | upVSecond
  | loVA1Full
  | loVFirst
  | loVSecond
  | upAA1Full
  | upAA1Restricted
  | upAFirst
  | upASecond
  deriving DecidableEq
def coefficients : SignTag → List ℚ
  | .upQA1Full => a1Coefficients .upQ
  | .upQFirst => firstCoefficients .upQ
  | .upQSecond => secondCoefficients .upQ
  | .loQA1Full => a1Coefficients .loQ
  | .loQFirst => firstCoefficients .loQ
  | .loQSecond => secondCoefficients .loQ
  | .upVA1Full => a1Coefficients .upV
  | .upVFirst => firstCoefficients .upV
  | .upVSecond => secondCoefficients .upV
  | .loVA1Full => a1Coefficients .loV
  | .loVFirst => firstCoefficients .loV
  | .loVSecond => secondCoefficients .loV
  | .upAA1Full => a1Coefficients .upA
  | .upAA1Restricted => a1Coefficients .upA
  | .upAFirst => firstCoefficients .upA
  | .upASecond => secondCoefficients .upA
end HlawkaSchatten.AboveExponent.Uniform.Data.PairSplit
