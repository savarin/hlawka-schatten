/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowBindings
public import HlawkaSchatten.AboveExponent.Uniform.Trial.ScalarValues

/-! All twenty-seven certificate powers bind to their literal same-row bases and exponents. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data

noncomputable def authoredPowerBase : PowerTag → ℝ → ℝ
  | .loTlo, x => 1 - 2 * analysisValue Rows.loB x
  | .loThi, x => 1 - 2 * analysisValue Rows.loL x
  | .loWlo, x => (2 + (1 - 2 * analysisValue Rows.loB x) *
      analysisValue (lowerCoefficients .loTlo) x) / 3
  | .loWhi, x => (2 + (1 - 2 * analysisValue Rows.loL x) *
      analysisValue (upperCoefficients .loThi) x) / 3
  | .loThree, _ => 3
  | .loTwo, _ => 2
  | .loQ, _ => 3 / 10
  | .loBase, _ => 13 / 100
  | .loV, _ => 17 / 25
  | .loBQ, x => 1 - analysisValue (upperCoefficients .loQ) x
  | .loBV, x => 1 - analysisValue (upperCoefficients .loV) x
  | .upRlo, x => analysisValue Rows.upL x
  | .upRhi, x => analysisValue Rows.upB x
  | .upRBeta, x => analysisValue Rows.upB x
  | .upTlo, x => 1 - 2 * analysisValue Rows.upB x
  | .upThi, x => 1 - 2 * analysisValue Rows.upL x
  | .upWlo, x => (2 + (1 - 2 * analysisValue Rows.upB x) *
      analysisValue (lowerCoefficients .upTlo) x) / 3
  | .upWhi, x => (2 + (1 - 2 * analysisValue Rows.upL x) *
      analysisValue (upperCoefficients .upThi) x) / 3
  | .upThree, _ => 3
  | .upTwo, _ => 2
  | .upQ, _ => 3 / 10
  | .upQBeta, _ => 61 / 200
  | .upV, _ => 17 / 25
  | .upA, _ => 7 / 10
  | .upBQ, x => 1 - analysisValue (upperCoefficients .upQ) x
  | .upBV, x => 1 - analysisValue (upperCoefficients .upV) x
  | .upBA, x => 1 - analysisValue (upperCoefficients .upA) x

noncomputable def authoredPowerExponent : PowerTag → ℝ → ℝ
  | .loTlo, x => analysisValue Rows.loP x - 1
  | .loThi, x => analysisValue Rows.loP x - 1
  | .loWlo, x => scalarTrialGamma (analysisValue Rows.loP x)
  | .loWhi, x => scalarTrialGamma (analysisValue Rows.loP x)
  | .loThree, x => 1 / analysisValue Rows.loP x
  | .loTwo, x => 1 / analysisValue Rows.loP x
  | .loQ, x => analysisValue Rows.loP x
  | .loBase, x => analysisValue Rows.loP x - 2
  | .loV, x => analysisValue Rows.loP x
  | .loBQ, x => 1 / analysisValue Rows.loP x
  | .loBV, x => 1 / analysisValue Rows.loP x
  | .upRlo, x => analysisValue Rows.upP x - 1
  | .upRhi, x => analysisValue Rows.upP x - 1
  | .upRBeta, x => analysisValue Rows.upP x - 2
  | .upTlo, x => analysisValue Rows.upP x - 1
  | .upThi, x => analysisValue Rows.upP x - 1
  | .upWlo, x => scalarTrialGamma (analysisValue Rows.upP x)
  | .upWhi, x => scalarTrialGamma (analysisValue Rows.upP x)
  | .upThree, x => 1 / analysisValue Rows.upP x
  | .upTwo, x => 1 / analysisValue Rows.upP x
  | .upQ, x => analysisValue Rows.upP x
  | .upQBeta, x => analysisValue Rows.upP x - 2
  | .upV, x => analysisValue Rows.upP x
  | .upA, x => analysisValue Rows.upP x
  | .upBQ, x => 1 / analysisValue Rows.upP x
  | .upBV, x => 1 / analysisValue Rows.upP x
  | .upBA, x => 1 / analysisValue Rows.upP x

private theorem value_singleton (q : ℚ) (x : ℝ) : analysisValue [q] x = (q : ℝ) := by
  simp [analysisValue]

theorem authoredPower_bindings (tag : PowerTag) (x : ℝ) :
    analysisValue (baseCoefficients tag) x = authoredPowerBase tag x ∧
      analysisValue (numeratorCoefficients tag) x / analysisValue (denominatorCoefficients tag) x =
        authoredPowerExponent tag x := by
  cases tag <;> constructor <;>
    simp only [authoredPowerBase, authoredPowerExponent, baseCoefficients,
      numeratorCoefficients, denominatorCoefficients, Rows.loS, Rows.upS, Rows.loBeta, Rows.upBeta,
      Rows.loTL, Rows.loTH, Rows.upTL, Rows.upTH, scalarTrialGamma,
      analysisValue_subtract, analysisValue_add, analysisValue_scale, analysisValue_multiply,
      value_singleton]
  all_goals norm_num
  all_goals ring

theorem authoredPower_value_eq (tag : PowerTag) (x : ℝ) :
    analysisValue (baseCoefficients tag) x ^
        (analysisValue (numeratorCoefficients tag) x / analysisValue (denominatorCoefficients tag) x) =
      authoredPowerBase tag x ^ authoredPowerExponent tag x := by
  rw [(authoredPower_bindings tag x).1, (authoredPower_bindings tag x).2]

end HlawkaSchatten.AboveExponent.Uniform
