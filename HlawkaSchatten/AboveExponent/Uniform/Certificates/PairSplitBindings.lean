/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.PairSplitSoundness
public import HlawkaSchatten.AboveExponent.Uniform.Polynomial.PositiveProposals
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.UpQA1Full
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.UpQFirst
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.UpQSecond
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.LoQA1Full
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.LoQFirst
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.LoQSecond
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.UpVA1Full
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.UpVFirst
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.UpVSecond
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.LoVA1Full
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.LoVFirst
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.LoVSecond
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.UpAA1Full
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.UpAFirst
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplit.UpASecond
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBQChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBQBounds
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBQChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBQBounds
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBVChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBVBounds
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBVChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoBVBounds
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBAChecks
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpBABounds
/-! The five original strict signs: actual same-x premises are paid internally, not added to a caller. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplitBindings
open Data.PairSplit

noncomputable def parameterDomain : CaseTag → Set ℝ
  | .upA => Set.Icc (8/25) 1
  | _ => Set.Icc 0 1

def originalTag : CaseTag → Data.MainSignTag
  | .upQ => .upLargeQ
  | .loQ => .loLargeQ
  | .upV => .upLargeV
  | .loV => .loLargeV
  | .upA => .upLargeA

theorem unit_domain {c : CaseTag} {x : ℝ} (hx : x ∈ parameterDomain c) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  cases c with
  | upQ => exact hx
  | loQ => exact hx
  | upV => exact hx
  | loV => exact hx
  | upA => exact ⟨by linarith [hx.1], hx.2⟩

theorem a1_positive (c : CaseTag) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (a1Coefficients c) x := by
  cases c with
  | upQ => exact PairSplit.UpQA1Full.positive hx
  | loQ => exact PairSplit.LoQA1Full.positive hx
  | upV => exact PairSplit.UpVA1Full.positive hx
  | loV => exact PairSplit.LoVA1Full.positive hx
  | upA => exact PairSplit.UpAA1Full.positive hx

theorem first_positive (c : CaseTag) {x : ℝ} (hx : x ∈ parameterDomain c) :
    0 < analysisValue (firstCoefficients c) x := by
  cases c with
  | upQ => exact PairSplit.UpQFirst.positive hx
  | loQ => exact PairSplit.LoQFirst.positive hx
  | upV => exact PairSplit.UpVFirst.positive hx
  | loV => exact PairSplit.LoVFirst.positive hx
  | upA => exact PairSplit.UpAFirst.positive hx

theorem second_positive (c : CaseTag) {x : ℝ} (hx : x ∈ parameterDomain c) :
    0 < analysisValue (secondCoefficients c) x := by
  cases c with
  | upQ => exact PairSplit.UpQSecond.positive hx
  | loQ => exact PairSplit.LoQSecond.positive hx
  | upV => exact PairSplit.UpVSecond.positive hx
  | loV => exact PairSplit.LoVSecond.positive hx
  | upA => exact PairSplit.UpASecond.positive hx

theorem b_positive (c : CaseTag) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (bCoefficients c) x := by
  cases c with
  | upQ =>
      exact PolynomialPositiveProposals.lower_value_pos Data.Powers.UpBQ.data
        Power.UpBQ.checks Power.UpBQ.approximation_lower hx
  | loQ =>
      exact PolynomialPositiveProposals.lower_value_pos Data.Powers.LoBQ.data
        Power.LoBQ.checks Power.LoBQ.approximation_lower hx
  | upV =>
      exact PolynomialPositiveProposals.lower_value_pos Data.Powers.UpBV.data
        Power.UpBV.checks Power.UpBV.approximation_lower hx
  | loV =>
      exact PolynomialPositiveProposals.lower_value_pos Data.Powers.LoBV.data
        Power.LoBV.checks Power.LoBV.approximation_lower hx
  | upA =>
      exact PolynomialPositiveProposals.lower_value_pos Data.Powers.UpBA.data
        Power.UpBA.checks Power.UpBA.approximation_lower hx

theorem endpoint_positive (c : CaseTag) : (0 : ℝ) < (endpoint c : ℝ) := by
  cases c <;> norm_num [endpoint]

theorem z_positive (c : CaseTag) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (zCoefficients c) x := by
  have hx0 := hx.1
  cases c <;>
    norm_num [zCoefficients, Data.MainRows.loZ, Data.MainRows.upZ, Data.MainRows.upY,
      Data.Rows.upP, analysisValue_add, analysisValue_subtract, analysisValue] <;> nlinarith

/-- Direct elementary positivity of the five literal quadratic witnesses, independent of either new sign. -/
theorem w_positive (c : CaseTag) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < analysisValue (wCoefficients c) x := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hm := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hs := sq_nonneg (x-1)
  cases c <;> norm_num [wCoefficients, analysisValue] <;> nlinarith

/-- E>0 is a consequence of the actual paid first sign and independent W/A1 positivity. -/
theorem e_positive (c : CaseTag) {x : ℝ} (hx : x ∈ parameterDomain c) :
    0 < analysisValue (eCoefficients c) x := by
  have hA1 := a1_positive c (unit_domain hx)
  have hW := w_positive c (unit_domain hx)
  have hF := first_positive c hx
  rw [firstCoefficients, PolynomialPairSplit.first_value] at hF
  by_contra hn
  have hbad := mul_nonpos_of_nonneg_of_nonpos hW.le (not_lt.mp hn)
  linarith only [hA1, hF, hbad]

theorem original_value (c : CaseTag) (x : ℝ) :
    analysisValue (Data.mainCoefficients (originalTag c)) x =
      4*analysisValue (vCoefficients c) x*analysisValue (a2Coefficients c) x*
          (analysisValue (eCoefficients c) x)^2-
        (analysisValue (zCoefficients c) x*analysisValue (bCoefficients c) x*(endpoint c : ℝ))*
          (analysisValue (a1Coefficients c) x)^2 := by
  have h := PolynomialPairSplit.original_product_value (vCoefficients c) (zCoefficients c)
    (a1Coefficients c) (a2Coefficients c) (eCoefficients c) (bCoefficients c) (endpoint c) x
  cases c <;>
    simpa only [originalTag, Data.mainCoefficients, vCoefficients, zCoefficients,
      a1Coefficients, a2Coefficients, eCoefficients, bCoefficients, endpoint] using h

theorem positive (c : CaseTag) {x : ℝ} (hx : x ∈ parameterDomain c) :
    0 < analysisValue (Data.mainCoefficients (originalTag c)) x := by
  have hA1 := a1_positive c (unit_domain hx)
  have hE := e_positive c hx
  have hd := mul_pos (mul_pos (z_positive c (unit_domain hx)) (b_positive c (unit_domain hx)))
    (endpoint_positive c)
  have hF := first_positive c hx
  rw [firstCoefficients, PolynomialPairSplit.first_value] at hF
  have hG := second_positive c hx
  rw [secondCoefficients, PolynomialPairSplit.second_value] at hG
  rw [original_value]
  exact quadratic_barrier_positive hA1.le hE hd hF hG

end HlawkaSchatten.AboveExponent.Uniform.Certificates.PairSplitBindings
