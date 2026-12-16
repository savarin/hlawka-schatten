/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Data.PowerDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.PaddingComposition
/-! The literal whole-row formulas. Every power proposal uses the SAME affine variable. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Data
open PolynomialCoefficientArithmetic
namespace MainRows
def loHPlus : List ℚ := addCoefficients (multiplyCoefficients (Rows.loB) ([2])) ([1])
def loY : List ℚ := subtractCoefficients (Rows.loP) ([3])
def loV : List ℚ := [(33 / 125)]
def loZ : List ℚ := [(129 / 25)]
def loMD : List ℚ := [(293 / 1000)]
def loMO : List ℚ := addCoefficients (multiplyCoefficients (subtractCoefficients (Rows.loP) ([(271 / 100)])) ([(67 / 500)])) ([(147 / 500)])
def loMW : List ℚ := [(29 / 100)]
def loLowChordWeight : List ℚ := scaleCoefficients (10 / 3) (subtractCoefficients ([3]) (Rows.loP))
def loRB : List ℚ := addCoefficients (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.loLowChordWeight)) (Rows.loB)) (multiplyCoefficients (multiplyCoefficients (MainRows.loLowChordWeight) ([(1367 / 500)])) (addCoefficients (multiplyCoefficients (Rows.loB) ([(7 / 10)])) ([(21 / 2000)])))
def loRH : List ℚ := multiplyCoefficients (Rows.loB) (MainRows.loRB)
def loRL : List ℚ := subtractCoefficients (multiplyCoefficients (multiplyCoefficients (Rows.loL) (multiplyCoefficients (Rows.loL) ([1]))) (addCoefficients (multiplyCoefficients (subtractCoefficients ([3]) (Rows.loP)) ([(27 / 10)])) ([1]))) ([(1 / 100000)])
def loTLo : List ℚ := lowerCoefficients .loTlo
def loTU : List ℚ := upperCoefficients .loTlo
def loTD : List ℚ := lowerCoefficients .loThi
def loTHi : List ℚ := upperCoefficients .loThi
def loYL : List ℚ := scaleCoefficients (1 / 3) (addCoefficients (multiplyCoefficients (Rows.loTL) (MainRows.loTLo)) ([2]))
def loYH : List ℚ := scaleCoefficients (1 / 3) (addCoefficients (multiplyCoefficients (Rows.loTH) (MainRows.loTHi)) ([2]))
def loWLo : List ℚ := lowerCoefficients .loWlo
def loWU : List ℚ := upperCoefficients .loWlo
def loWD : List ℚ := lowerCoefficients .loWhi
def loWHi : List ℚ := upperCoefficients .loWhi
def loWPlus : List ℚ := addCoefficients (MainRows.loWU) (scaleCoefficients (1 / 3) (multiplyCoefficients (Rows.loTL) (subtractCoefficients (MainRows.loTU) (MainRows.loTLo))))
def loWMinus : List ℚ := subtractCoefficients (MainRows.loWD) (scaleCoefficients (1 / 3) (multiplyCoefficients (Rows.loTH) (subtractCoefficients (MainRows.loTHi) (MainRows.loTD))))
def loThreeLo : List ℚ := lowerCoefficients .loThree
def loThreeHi : List ℚ := upperCoefficients .loThree
def loDeltaLo : List ℚ := scaleCoefficients (1 / 3) (multiplyCoefficients (MainRows.loThreeLo) ([2]))
def loDeltaHi : List ℚ := scaleCoefficients (1 / 3) (multiplyCoefficients (MainRows.loThreeHi) ([2]))
def loKappaHi : List ℚ := upperCoefficients .loTwo
def loQHi : List ℚ := upperCoefficients .loQ
def loC0 : List ℚ := subtractCoefficients ([1]) (multiplyCoefficients (multiplyCoefficients (Rows.loB) ([2])) (MainRows.loRH))
def loG : List ℚ := multiplyCoefficients (MainRows.loC0) (subtractCoefficients ([1]) (MainRows.loRH))
def loJ : List ℚ := addCoefficients (MainRows.loTHi) ([1])
def loF : List ℚ := multiplyCoefficients (MainRows.loC0) (addCoefficients (MainRows.loTLo) (multiplyCoefficients (addCoefficients (MainRows.loTLo) ([2])) (MainRows.loRL)))
def loI : List ℚ := addCoefficients (MainRows.loTLo) ([1])
def loWeightLo : List ℚ := multiplyCoefficients (multiplyCoefficients (MainRows.loV) (addCoefficients (multiplyCoefficients (Rows.loL) ([2])) ([1]))) (MainRows.loWLo)
def loWeightHi : List ℚ := multiplyCoefficients (multiplyCoefficients (MainRows.loV) (MainRows.loHPlus)) (MainRows.loWHi)
def loReserve : List ℚ := subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loMO) ([2])) (MainRows.loZ)) (multiplyCoefficients (MainRows.loHPlus) (multiplyCoefficients (MainRows.loHPlus) ([1])))
def loLongK : List ℚ := addCoefficients (multiplyCoefficients (subtractCoefficients (Rows.loP) ([(271 / 100)])) ([(177 / 1000)])) ([(119 / 200)])
def loShortK : List ℚ := [(29 / 125)]
def loTotalK : List ℚ := addCoefficients (multiplyCoefficients (subtractCoefficients (Rows.loP) ([(271 / 100)])) ([(17 / 100)])) ([(119 / 200)])
def loTotalAlpha : List ℚ := multiplyCoefficients (multiplyCoefficients (Rows.loP) (Rows.loBeta)) (addCoefficients (scaleCoefficients (1 / 6) (subtractCoefficients (MainRows.loYH) (multiplyCoefficients (MainRows.loWeightLo) ([2])))) (scaleCoefficients (1 / 24) (multiplyCoefficients (subtractCoefficients ([3]) (Rows.loP)) (subtractCoefficients (MainRows.loYH) (multiplyCoefficients (MainRows.loWeightLo) ([3]))))))
def loPairQA1 : List ℚ := subtractCoefficients (multiplyCoefficients (Rows.loP) (subtractCoefficients ([1]) (lowerCoefficients .loBQ))) (multiplyCoefficients (subtractCoefficients (multiplyCoefficients (multiplyCoefficients (Rows.loP) (MainRows.loC0)) ([(3 / 10)])) (multiplyCoefficients (multiplyCoefficients (Rows.loS) ([2])) (Rows.loB))) (MainRows.loRL))
def loPairQA2 : List ℚ := subtractCoefficients (multiplyCoefficients (addCoefficients (subtractCoefficients (lowerCoefficients .loBQ) ([1])) (lowerCoefficients .loQ)) ([(3 / 10)])) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loKappaHi) (Rows.loB)) (upperCoefficients .loQ)) (lowerCoefficients .loBQ))
def loPairQE : List ℚ := subtractCoefficients (multiplyCoefficients (Rows.loP) ([(3 / 10)])) (multiplyCoefficients (multiplyCoefficients (MainRows.loKappaHi) (Rows.loB)) (subtractCoefficients (Rows.loP) (lowerCoefficients .loQ)))
def loPairVA1 : List ℚ := subtractCoefficients (multiplyCoefficients (Rows.loP) (subtractCoefficients ([1]) (lowerCoefficients .loBV))) (multiplyCoefficients (subtractCoefficients (multiplyCoefficients (multiplyCoefficients (Rows.loP) (MainRows.loC0)) ([(17 / 25)])) (multiplyCoefficients (multiplyCoefficients (Rows.loS) ([2])) (Rows.loB))) (MainRows.loRL))
def loPairVA2 : List ℚ := subtractCoefficients (multiplyCoefficients (addCoefficients (subtractCoefficients (lowerCoefficients .loBV) ([1])) (lowerCoefficients .loV)) ([(17 / 25)])) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loKappaHi) (Rows.loB)) (upperCoefficients .loV)) (lowerCoefficients .loBV))
def loPairVE : List ℚ := subtractCoefficients (multiplyCoefficients (Rows.loP) ([(17 / 25)])) (multiplyCoefficients (multiplyCoefficients (MainRows.loKappaHi) (Rows.loB)) (subtractCoefficients (Rows.loP) (lowerCoefficients .loV)))
def upHPlus : List ℚ := addCoefficients (multiplyCoefficients (Rows.upB) ([2])) ([1])
def upY : List ℚ := subtractCoefficients (Rows.upP) ([3])
def upV : List ℚ := subtractCoefficients ([(11 / 40)]) (multiplyCoefficients (MainRows.upY) ([(39 / 1000)]))
def upZ : List ℚ := addCoefficients (MainRows.upY) ([(11 / 2)])
def upMD : List ℚ := [(237 / 1000)]
def upMO : List ℚ := addCoefficients (multiplyCoefficients (MainRows.upY) ([(23 / 200)])) ([(159 / 500)])
def upMW : List ℚ := subtractCoefficients ([(251 / 1000)]) (multiplyCoefficients (MainRows.upY) ([(23 / 500)]))
def upRB : List ℚ := upperCoefficients .upRBeta
def upRH : List ℚ := upperCoefficients .upRhi
def upRL : List ℚ := lowerCoefficients .upRlo
def upTLo : List ℚ := lowerCoefficients .upTlo
def upTU : List ℚ := upperCoefficients .upTlo
def upTD : List ℚ := lowerCoefficients .upThi
def upTHi : List ℚ := upperCoefficients .upThi
def upYL : List ℚ := scaleCoefficients (1 / 3) (addCoefficients (multiplyCoefficients (Rows.upTL) (MainRows.upTLo)) ([2]))
def upYH : List ℚ := scaleCoefficients (1 / 3) (addCoefficients (multiplyCoefficients (Rows.upTH) (MainRows.upTHi)) ([2]))
def upWLo : List ℚ := lowerCoefficients .upWlo
def upWU : List ℚ := upperCoefficients .upWlo
def upWD : List ℚ := lowerCoefficients .upWhi
def upWHi : List ℚ := upperCoefficients .upWhi
def upWPlus : List ℚ := addCoefficients (MainRows.upWU) (scaleCoefficients (1 / 3) (multiplyCoefficients (Rows.upTL) (subtractCoefficients (MainRows.upTU) (MainRows.upTLo))))
def upWMinus : List ℚ := subtractCoefficients (MainRows.upWD) (scaleCoefficients (1 / 3) (multiplyCoefficients (Rows.upTH) (subtractCoefficients (MainRows.upTHi) (MainRows.upTD))))
def upThreeLo : List ℚ := lowerCoefficients .upThree
def upThreeHi : List ℚ := upperCoefficients .upThree
def upDeltaLo : List ℚ := scaleCoefficients (1 / 3) (multiplyCoefficients (MainRows.upThreeLo) ([2]))
def upDeltaHi : List ℚ := scaleCoefficients (1 / 3) (multiplyCoefficients (MainRows.upThreeHi) ([2]))
def upKappaHi : List ℚ := upperCoefficients .upTwo
def upQHi : List ℚ := upperCoefficients .upQ
def upC0 : List ℚ := subtractCoefficients ([1]) (multiplyCoefficients (multiplyCoefficients (Rows.upB) ([2])) (MainRows.upRH))
def upG : List ℚ := multiplyCoefficients (MainRows.upC0) (subtractCoefficients ([1]) (MainRows.upRH))
def upJ : List ℚ := addCoefficients (MainRows.upTHi) ([1])
def upF : List ℚ := multiplyCoefficients (MainRows.upC0) (addCoefficients (MainRows.upTLo) (multiplyCoefficients (addCoefficients (MainRows.upTLo) ([2])) (MainRows.upRL)))
def upI : List ℚ := addCoefficients (MainRows.upTLo) ([1])
def upWeightLo : List ℚ := multiplyCoefficients (multiplyCoefficients (MainRows.upV) (addCoefficients (multiplyCoefficients (Rows.upL) ([2])) ([1]))) (MainRows.upWLo)
def upWeightHi : List ℚ := multiplyCoefficients (multiplyCoefficients (MainRows.upV) (MainRows.upHPlus)) (MainRows.upWHi)
def upReserve : List ℚ := subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upMO) ([2])) (MainRows.upZ)) (multiplyCoefficients (MainRows.upHPlus) (multiplyCoefficients (MainRows.upHPlus) ([1])))
def upD0 : List ℚ := addCoefficients (subtractCoefficients ([(627 / 1000)]) (multiplyCoefficients (MainRows.upY) ([(3 / 40)]))) (multiplyCoefficients (multiplyCoefficients (MainRows.upY) (multiplyCoefficients (MainRows.upY) ([1]))) ([(21 / 500)]))
def upO0 : List ℚ := addCoefficients (multiplyCoefficients (MainRows.upY) ([(73 / 1000)])) ([(719 / 1000)])
def upPairQA1 : List ℚ := subtractCoefficients (multiplyCoefficients (Rows.upP) (subtractCoefficients ([1]) (lowerCoefficients .upBQ))) (multiplyCoefficients (subtractCoefficients (multiplyCoefficients (multiplyCoefficients (Rows.upP) (MainRows.upC0)) ([(3 / 10)])) (multiplyCoefficients (multiplyCoefficients (Rows.upS) ([2])) (Rows.upB))) (MainRows.upRL))
def upPairQA2 : List ℚ := subtractCoefficients (multiplyCoefficients (addCoefficients (subtractCoefficients (lowerCoefficients .upBQ) ([1])) (lowerCoefficients .upQ)) ([(3 / 10)])) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upKappaHi) (Rows.upB)) (upperCoefficients .upQ)) (lowerCoefficients .upBQ))
def upPairQE : List ℚ := subtractCoefficients (multiplyCoefficients (Rows.upP) ([(3 / 10)])) (multiplyCoefficients (multiplyCoefficients (MainRows.upKappaHi) (Rows.upB)) (subtractCoefficients (Rows.upP) (lowerCoefficients .upQ)))
def upPairVA1 : List ℚ := subtractCoefficients (multiplyCoefficients (Rows.upP) (subtractCoefficients ([1]) (lowerCoefficients .upBV))) (multiplyCoefficients (subtractCoefficients (multiplyCoefficients (multiplyCoefficients (Rows.upP) (MainRows.upC0)) ([(17 / 25)])) (multiplyCoefficients (multiplyCoefficients (Rows.upS) ([2])) (Rows.upB))) (MainRows.upRL))
def upPairVA2 : List ℚ := subtractCoefficients (multiplyCoefficients (addCoefficients (subtractCoefficients (lowerCoefficients .upBV) ([1])) (lowerCoefficients .upV)) ([(17 / 25)])) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upKappaHi) (Rows.upB)) (upperCoefficients .upV)) (lowerCoefficients .upBV))
def upPairVE : List ℚ := subtractCoefficients (multiplyCoefficients (Rows.upP) ([(17 / 25)])) (multiplyCoefficients (multiplyCoefficients (MainRows.upKappaHi) (Rows.upB)) (subtractCoefficients (Rows.upP) (lowerCoefficients .upV)))
def upPairAA1 : List ℚ := subtractCoefficients (multiplyCoefficients (Rows.upP) (subtractCoefficients ([1]) (lowerCoefficients .upBA))) (multiplyCoefficients (subtractCoefficients (multiplyCoefficients (multiplyCoefficients (Rows.upP) (MainRows.upC0)) ([(7 / 10)])) (multiplyCoefficients (multiplyCoefficients (Rows.upS) ([2])) (Rows.upB))) (MainRows.upRL))
def upPairAA2 : List ℚ := subtractCoefficients (multiplyCoefficients (addCoefficients (subtractCoefficients (lowerCoefficients .upBA) ([1])) (lowerCoefficients .upA)) ([(7 / 10)])) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upKappaHi) (Rows.upB)) (upperCoefficients .upA)) (lowerCoefficients .upBA))
def upPairAE : List ℚ := subtractCoefficients (multiplyCoefficients (Rows.upP) ([(7 / 10)])) (multiplyCoefficients (multiplyCoefficients (MainRows.upKappaHi) (Rows.upB)) (subtractCoefficients (Rows.upP) (lowerCoefficients .upA)))
end MainRows
inductive MainSignTag where
  | loRPositive
  | loRNegative
  | loBracketMax
  | loPowerMax
  | loFplus
  | loFminus
  | loGuard
  | loQpow
  | loQdomain
  | loAllocation1
  | loM
  | loAllocation2
  | loSign
  | loF
  | loThirdupper
  | loLongdisc
  | loLongcd
  | loLongco
  | loShortdisc
  | loShortcd
  | loShortco
  | loWdisc
  | loCw
  | loSmallR
  | loSmallJ
  | loBQ
  | loRevQ
  | loLargeQ
  | loRevV
  | loLargeV
  | upRPositive
  | upRNegative
  | upBracketMax
  | upPowerMax
  | upFplus
  | upFminus
  | upGuard
  | upQpow
  | upQdomain
  | upAllocation1
  | upM
  | upAllocation2
  | upSign
  | upF
  | upLong
  | upTotal
  | upSmallv
  | upLongcd
  | upLongco
  | upShortcd
  | upShortco
  | upCw
  | upD
  | upO
  | upDmin
  | upOned
  | upOneo
  | upSmallR
  | upSmallJ
  | upBQ
  | upRevQ
  | upLargeQ
  | upRevV
  | upLargeV
  | upRevA
  | upLargeA
  deriving DecidableEq

def mainCoefficients : MainSignTag → List ℚ
  | .loRPositive => Rows.loB
  | .loRNegative => addCoefficients (Rows.loL) ([(1 / 500)])
  | .loBracketMax => subtractCoefficients ([(8 / 125)]) (Rows.loB)
  | .loPowerMax => subtractCoefficients ([(3 / 500)]) (MainRows.loRH)
  | .loFplus => addCoefficients (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.loWPlus)) (subtractCoefficients ([1]) (MainRows.loRH))) (multiplyCoefficients (addCoefficients (MainRows.loTU) ([1])) (subtractCoefficients (subtractCoefficients (MainRows.loDeltaLo) ([1])) (multiplyCoefficients (subtractCoefficients ([1]) (multiplyCoefficients (Rows.loB) ([(53 / 50)]))) (MainRows.loRH))))
  | .loFminus => scaleCoefficients (-1) (addCoefficients (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.loWMinus)) (subtractCoefficients ([1]) (MainRows.loRL))) (multiplyCoefficients (addCoefficients (MainRows.loTD) ([1])) (subtractCoefficients (subtractCoefficients (MainRows.loDeltaHi) ([1])) (multiplyCoefficients (subtractCoefficients ([1]) (multiplyCoefficients (Rows.loL) ([(31 / 20)]))) (MainRows.loRL)))))
  | .loGuard => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (Rows.loBeta) ([(11 / 20)])) (subtractCoefficients ([1]) (MainRows.loQHi))) (subtractCoefficients ([(3 / 10)]) (multiplyCoefficients (MainRows.loKappaHi) (Rows.loB)))) (multiplyCoefficients (MainRows.loKappaHi) (Rows.loB))
  | .loQpow => subtractCoefficients ([(1 / 25)]) (MainRows.loQHi)
  | .loQdomain => subtractCoefficients ([(3 / 10)]) (multiplyCoefficients (MainRows.loKappaHi) (Rows.loB))
  | .loAllocation1 => subtractCoefficients (subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loMD) ([2])) (MainRows.loMO)) (MainRows.loZ)) (multiplyCoefficients (MainRows.loMO) ([2]))) (multiplyCoefficients (MainRows.loMD) (multiplyCoefficients (Rows.loTH) (multiplyCoefficients (Rows.loTH) ([1]))))
  | .loM => MainRows.loReserve
  | .loAllocation2 => subtractCoefficients (multiplyCoefficients (subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loZ) ([4])) (MainRows.loMW)) ([3])) (MainRows.loReserve)) (multiplyCoefficients (multiplyCoefficients (MainRows.loZ) ([4])) (MainRows.loMW))
  | .loSign => subtractCoefficients (multiplyCoefficients (Rows.loTL) ([2])) (multiplyCoefficients (MainRows.loDeltaHi) (MainRows.loHPlus))
  | .loF => MainRows.loF
  | .loThirdupper => subtractCoefficients (MainRows.loYL) (multiplyCoefficients (MainRows.loWeightHi) ([3]))
  | .loLongdisc => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loLongK) ([4])) (subtractCoefficients (scaleCoefficients (1 / 2) (multiplyCoefficients (Rows.loS) (subtractCoefficients ([1]) (scaleCoefficients 1 (MainRows.loV))))) (MainRows.loLongK))) (Rows.loTL)) (MainRows.loTLo)) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (Rows.loP) (Rows.loBeta)) (addCoefficients (scaleCoefficients (1 / 6) (subtractCoefficients ([1]) (multiplyCoefficients (scaleCoefficients 1 (MainRows.loV)) ([2])))) (scaleCoefficients (1 / 24) (multiplyCoefficients (subtractCoefficients ([3]) (Rows.loP)) (subtractCoefficients ([1]) (multiplyCoefficients (scaleCoefficients 1 (MainRows.loV)) ([3]))))))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (Rows.loP) (Rows.loBeta)) (addCoefficients (scaleCoefficients (1 / 6) (subtractCoefficients ([1]) (multiplyCoefficients (scaleCoefficients 1 (MainRows.loV)) ([2])))) (scaleCoefficients (1 / 24) (multiplyCoefficients (subtractCoefficients ([3]) (Rows.loP)) (subtractCoefficients ([1]) (multiplyCoefficients (scaleCoefficients 1 (MainRows.loV)) ([3]))))))) ([1]))) (addCoefficients (multiplyCoefficients (Rows.loTL) (MainRows.loTLo)) ([2])))
  | .loLongcd => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loG) (MainRows.loTLo)) (MainRows.loLongK)) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loMD) ([1])) (MainRows.loJ)) (Rows.loTL))
  | .loLongco => subtractCoefficients (multiplyCoefficients (MainRows.loG) (MainRows.loLongK)) (multiplyCoefficients (multiplyCoefficients (MainRows.loMO) ([1])) (MainRows.loJ))
  | .loShortdisc => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loShortK) ([4])) (subtractCoefficients (scaleCoefficients (1 / 2) (multiplyCoefficients (Rows.loS) (subtractCoefficients ([1]) (scaleCoefficients (50 / 19) (MainRows.loV))))) (MainRows.loShortK))) (Rows.loTL)) (MainRows.loTLo)) (multiplyCoefficients (multiplyCoefficients (scaleCoefficients (1 / 3) (multiplyCoefficients (Rows.loBeta) (subtractCoefficients (multiplyCoefficients (scaleCoefficients (50 / 19) (MainRows.loV)) ([2])) ([1])))) (multiplyCoefficients (scaleCoefficients (1 / 3) (multiplyCoefficients (Rows.loBeta) (subtractCoefficients (multiplyCoefficients (scaleCoefficients (50 / 19) (MainRows.loV)) ([2])) ([1])))) ([1]))) (addCoefficients (multiplyCoefficients (Rows.loTL) (MainRows.loTLo)) ([2])))
  | .loShortcd => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loG) (MainRows.loTLo)) (MainRows.loShortK)) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loMD) ([(19 / 50)])) (MainRows.loJ)) (Rows.loTL))
  | .loShortco => subtractCoefficients (multiplyCoefficients (MainRows.loG) (MainRows.loShortK)) (multiplyCoefficients (multiplyCoefficients (MainRows.loMO) ([(19 / 50)])) (MainRows.loJ))
  | .loWdisc => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loTotalK) ([4])) (subtractCoefficients (scaleCoefficients (1 / 2) (multiplyCoefficients (Rows.loS) (subtractCoefficients (MainRows.loYL) (MainRows.loWeightHi)))) (multiplyCoefficients (MainRows.loTotalK) (MainRows.loYL)))) (multiplyCoefficients (MainRows.loYH) (multiplyCoefficients (MainRows.loYH) ([1])))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loTotalAlpha) (multiplyCoefficients (MainRows.loTotalAlpha) ([1]))) ([3])) (MainRows.loYL))
  | .loCw => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loF) (MainRows.loWLo)) (MainRows.loTotalK)) (multiplyCoefficients (multiplyCoefficients (MainRows.loMW) (MainRows.loI)) (MainRows.loYH))
  | .loSmallR => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loV) ([4])) (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.loQHi)) (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.loQHi)) ([1])))) (Rows.loP)) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loZ) ([1])) ([(7 / 4)])) (multiplyCoefficients (Rows.loS) (multiplyCoefficients (Rows.loS) ([1])))) (MainRows.loRB))
  | .loSmallJ => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loV) ([4])) (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.loQHi)) (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.loQHi)) ([1])))) (multiplyCoefficients (multiplyCoefficients (MainRows.loZ) ([1])) (multiplyCoefficients (multiplyCoefficients (scaleCoefficients (1 / 2) (Rows.loS)) (upperCoefficients .loBase)) (addCoefficients (multiplyCoefficients (Rows.loBeta) (subtractCoefficients (scaleCoefficients (100 / 39) (addCoefficients (multiplyCoefficients (Rows.loB) ([2])) ([(61 / 200)]))) ([1]))) ([1]))))
  | .loBQ => subtractCoefficients (multiplyCoefficients (lowerCoefficients .loBQ) ([(61 / 200)])) ([(3 / 10)])
  | .loRevQ => MainRows.loPairQA2
  | .loLargeQ => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loV) ([4])) (MainRows.loPairQA2)) (multiplyCoefficients (MainRows.loPairQE) (multiplyCoefficients (MainRows.loPairQE) ([1])))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loZ) (multiplyCoefficients (MainRows.loPairQA1) (multiplyCoefficients (MainRows.loPairQA1) ([1])))) (lowerCoefficients .loBQ)) ([(3 / 10)]))
  | .loRevV => MainRows.loPairVA2
  | .loLargeV => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loV) ([4])) (MainRows.loPairVA2)) (multiplyCoefficients (MainRows.loPairVE) (multiplyCoefficients (MainRows.loPairVE) ([1])))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.loZ) (multiplyCoefficients (MainRows.loPairVA1) (multiplyCoefficients (MainRows.loPairVA1) ([1])))) (lowerCoefficients .loBV)) ([(17 / 25)]))
  | .upRPositive => Rows.upB
  | .upRNegative => addCoefficients (Rows.upL) ([0])
  | .upBracketMax => subtractCoefficients ([(33 / 250)]) (Rows.upB)
  | .upPowerMax => subtractCoefficients ([(3 / 500)]) (MainRows.upRH)
  | .upFplus => addCoefficients (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.upWPlus)) (subtractCoefficients ([1]) (MainRows.upRH))) (multiplyCoefficients (addCoefficients (MainRows.upTU) ([1])) (subtractCoefficients (subtractCoefficients (MainRows.upDeltaLo) ([1])) (multiplyCoefficients (subtractCoefficients ([1]) (multiplyCoefficients (Rows.upB) ([(53 / 50)]))) (MainRows.upRH))))
  | .upFminus => scaleCoefficients (-1) (addCoefficients (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.upWMinus)) (subtractCoefficients ([1]) (MainRows.upRL))) (multiplyCoefficients (addCoefficients (MainRows.upTD) ([1])) (subtractCoefficients (subtractCoefficients (MainRows.upDeltaHi) ([1])) (multiplyCoefficients (subtractCoefficients ([1]) (multiplyCoefficients (Rows.upL) ([(31 / 20)]))) (MainRows.upRL)))))
  | .upGuard => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (Rows.upBeta) ([(11 / 20)])) (subtractCoefficients ([1]) (MainRows.upQHi))) (subtractCoefficients ([(3 / 10)]) (multiplyCoefficients (MainRows.upKappaHi) (Rows.upB)))) (multiplyCoefficients (MainRows.upKappaHi) (Rows.upB))
  | .upQpow => subtractCoefficients ([(1 / 25)]) (MainRows.upQHi)
  | .upQdomain => subtractCoefficients ([(3 / 10)]) (multiplyCoefficients (MainRows.upKappaHi) (Rows.upB))
  | .upAllocation1 => subtractCoefficients (subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upMD) ([2])) (MainRows.upMO)) (MainRows.upZ)) (multiplyCoefficients (MainRows.upMO) ([2]))) (multiplyCoefficients (MainRows.upMD) (multiplyCoefficients (Rows.upTH) (multiplyCoefficients (Rows.upTH) ([1]))))
  | .upM => MainRows.upReserve
  | .upAllocation2 => subtractCoefficients (multiplyCoefficients (subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upZ) ([4])) (MainRows.upMW)) ([3])) (MainRows.upReserve)) (multiplyCoefficients (multiplyCoefficients (MainRows.upZ) ([4])) (MainRows.upMW))
  | .upSign => subtractCoefficients (multiplyCoefficients (Rows.upTL) ([2])) (multiplyCoefficients (MainRows.upDeltaHi) (MainRows.upHPlus))
  | .upF => MainRows.upF
  | .upLong => subtractCoefficients ([1]) (multiplyCoefficients (Rows.upS) (MainRows.upV))
  | .upTotal => subtractCoefficients (MainRows.upYL) (multiplyCoefficients (Rows.upS) (MainRows.upWeightHi))
  | .upSmallv => subtractCoefficients ([2]) (scaleCoefficients (50 / 19) (multiplyCoefficients (Rows.upBeta) (MainRows.upV)))
  | .upLongcd => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upG) (MainRows.upTLo)) (subtractCoefficients (Rows.upS) (scaleCoefficients 1 (MainRows.upV)))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upMD) ([1])) (MainRows.upJ)) (Rows.upTL)) (Rows.upP))
  | .upLongco => subtractCoefficients (multiplyCoefficients (MainRows.upG) (subtractCoefficients (Rows.upS) (scaleCoefficients 1 (MainRows.upV)))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upMO) ([1])) (MainRows.upJ)) (Rows.upP))
  | .upShortcd => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upG) (MainRows.upTLo)) (subtractCoefficients (Rows.upS) (scaleCoefficients (50 / 19) (MainRows.upV)))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upMD) ([(19 / 50)])) (MainRows.upJ)) (Rows.upTL)) (Rows.upP))
  | .upShortco => subtractCoefficients (multiplyCoefficients (MainRows.upG) (subtractCoefficients (Rows.upS) (scaleCoefficients (50 / 19) (MainRows.upV)))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upMO) ([(19 / 50)])) (MainRows.upJ)) (Rows.upP))
  | .upCw => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upF) (MainRows.upWLo)) (subtractCoefficients (multiplyCoefficients (Rows.upS) (MainRows.upYL)) (MainRows.upWeightHi))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upMW) (Rows.upP)) (MainRows.upI)) (MainRows.upYH)) (MainRows.upYL))
  | .upD => subtractCoefficients (multiplyCoefficients (Rows.upTL) (MainRows.upWLo)) (multiplyCoefficients (multiplyCoefficients (MainRows.upD0) (MainRows.upThreeHi)) (MainRows.upYH))
  | .upO => subtractCoefficients (MainRows.upWLo) (multiplyCoefficients (multiplyCoefficients (MainRows.upO0) (MainRows.upThreeHi)) (MainRows.upYH))
  | .upDmin => subtractCoefficients (MainRows.upD0) ([(59 / 100)])
  | .upOned => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upG) ([3])) (MainRows.upYL)) (multiplyCoefficients (MainRows.upO0) (multiplyCoefficients (MainRows.upO0) ([1])))) (subtractCoefficients (scaleCoefficients (1 / 2) (addCoefficients (MainRows.upD0) ([1]))) (multiplyCoefficients (MainRows.upY) (subtractCoefficients ([1]) (scaleCoefficients (1 / 2) (addCoefficients (MainRows.upD0) ([1]))))))) (multiplyCoefficients (Rows.upS) (subtractCoefficients (scaleCoefficients (1 / 2) (multiplyCoefficients (subtractCoefficients ([1]) (scaleCoefficients (50 / 19) (MainRows.upV))) (scaleCoefficients (1 / 2) (addCoefficients (MainRows.upD0) ([1]))))) (scaleCoefficients (1 / 12) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (addCoefficients (scaleCoefficients (50 / 19) (MainRows.upV)) ([1])) ([(201 / 200)])) (Rows.upBeta)) (subtractCoefficients ([1]) (MainRows.upD0))))))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upMD) (scaleCoefficients (1 / 2) (addCoefficients (MainRows.upD0) ([1])))) (MainRows.upJ)) ([(19 / 50)]))
  | .upOneo => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upG) ([3])) (MainRows.upYL)) (multiplyCoefficients (MainRows.upO0) (multiplyCoefficients (MainRows.upO0) ([1])))) (subtractCoefficients (scaleCoefficients (1 / 2) (addCoefficients (MainRows.upO0) ([1]))) (multiplyCoefficients (MainRows.upY) (subtractCoefficients ([1]) (scaleCoefficients (1 / 2) (addCoefficients (MainRows.upO0) ([1]))))))) (multiplyCoefficients (Rows.upS) (subtractCoefficients (scaleCoefficients (1 / 2) (multiplyCoefficients (subtractCoefficients ([1]) (scaleCoefficients (50 / 19) (MainRows.upV))) (scaleCoefficients (1 / 2) (addCoefficients (MainRows.upO0) ([1]))))) (scaleCoefficients (1 / 12) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (addCoefficients (scaleCoefficients (50 / 19) (MainRows.upV)) ([1])) ([(201 / 200)])) (Rows.upBeta)) (subtractCoefficients ([1]) (MainRows.upO0))))))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upMO) (scaleCoefficients (1 / 2) (addCoefficients (MainRows.upO0) ([1])))) (MainRows.upJ)) ([(19 / 50)]))
  | .upSmallR => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upV) ([4])) (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.upQHi)) (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.upQHi)) ([1])))) (Rows.upP)) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upZ) ([(17 / 14)])) ([(7 / 4)])) (multiplyCoefficients (Rows.upS) (multiplyCoefficients (Rows.upS) ([1])))) (MainRows.upRB))
  | .upSmallJ => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upV) ([4])) (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.upQHi)) (multiplyCoefficients (subtractCoefficients ([1]) (MainRows.upQHi)) ([1])))) (multiplyCoefficients (multiplyCoefficients (MainRows.upZ) ([(17 / 14)])) (multiplyCoefficients (scaleCoefficients (1 / 6) (Rows.upS)) (addCoefficients (multiplyCoefficients (MainRows.upRB) ([2])) (upperCoefficients .upQBeta))))
  | .upBQ => subtractCoefficients (multiplyCoefficients (lowerCoefficients .upBQ) ([(61 / 200)])) ([(3 / 10)])
  | .upRevQ => MainRows.upPairQA2
  | .upLargeQ => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upV) ([4])) (MainRows.upPairQA2)) (multiplyCoefficients (MainRows.upPairQE) (multiplyCoefficients (MainRows.upPairQE) ([1])))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upZ) (multiplyCoefficients (MainRows.upPairQA1) (multiplyCoefficients (MainRows.upPairQA1) ([1])))) (lowerCoefficients .upBQ)) ([(3 / 10)]))
  | .upRevV => MainRows.upPairVA2
  | .upLargeV => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upV) ([4])) (MainRows.upPairVA2)) (multiplyCoefficients (MainRows.upPairVE) (multiplyCoefficients (MainRows.upPairVE) ([1])))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upZ) (multiplyCoefficients (MainRows.upPairVA1) (multiplyCoefficients (MainRows.upPairVA1) ([1])))) (lowerCoefficients .upBV)) ([(17 / 25)]))
  | .upRevA => MainRows.upPairAA2
  | .upLargeA => subtractCoefficients (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upV) ([4])) (MainRows.upPairAA2)) (multiplyCoefficients (MainRows.upPairAE) (multiplyCoefficients (MainRows.upPairAE) ([1])))) (multiplyCoefficients (multiplyCoefficients (multiplyCoefficients (MainRows.upZ) (multiplyCoefficients (MainRows.upPairAA1) (multiplyCoefficients (MainRows.upPairAA1) ([1])))) (lowerCoefficients .upBA)) ([(7 / 10)]))
end HlawkaSchatten.AboveExponent.Uniform.Data
