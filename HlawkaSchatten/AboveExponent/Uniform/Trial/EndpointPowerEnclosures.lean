/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.PowerExpressions
public import HlawkaSchatten.AboveExponent.Uniform.Data.MainDefinitions
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoTlo
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoThi
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWlo
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.LoWhi
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpTlo
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpThi
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpWlo
public import HlawkaSchatten.AboveExponent.Uniform.Certificates.Power.UpWhi

/-! All eight endpoint power bounds on each literal row, with the finite proofs supplied internally. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Data Set

structure EndpointPowerEnclosures
    (p lower upper Tlo Tu Td Th Wlo Wu Wd Wh : ℝ) : Prop where
  t_lower : Tlo ≤ (1 - 2 * upper) ^ (p - 1)
  t_upper : (1 - 2 * upper) ^ (p - 1) ≤ Tu
  t_high_lower : Td ≤ (1 - 2 * lower) ^ (p - 1)
  t_high_upper : (1 - 2 * lower) ^ (p - 1) ≤ Th
  w_lower : Wlo ≤ ((2 + (1 - 2 * upper) * Tlo) / 3) ^ scalarTrialGamma p
  w_upper : ((2 + (1 - 2 * upper) * Tlo) / 3) ^ scalarTrialGamma p ≤ Wu
  w_high_lower : Wd ≤ ((2 + (1 - 2 * lower) * Th) / 3) ^ scalarTrialGamma p
  w_high_upper : ((2 + (1 - 2 * lower) * Th) / 3) ^ scalarTrialGamma p ≤ Wh

private theorem literal_enclosure {tag : PowerTag} {x : ℝ}
    (h : (1 - (errorConstant tag : ℝ)) * analysisValue (approximationCoefficients tag) x ≤
        analysisValue (baseCoefficients tag) x ^
          (analysisValue (numeratorCoefficients tag) x / analysisValue (denominatorCoefficients tag) x) ∧
      analysisValue (baseCoefficients tag) x ^
          (analysisValue (numeratorCoefficients tag) x / analysisValue (denominatorCoefficients tag) x) ≤
        (upperMultiplier tag : ℝ) * analysisValue (approximationCoefficients tag) x) :
    analysisValue (lowerCoefficients tag) x ≤ authoredPowerBase tag x ^ authoredPowerExponent tag x ∧
      authoredPowerBase tag x ^ authoredPowerExponent tag x ≤ analysisValue (upperCoefficients tag) x := by
  simpa only [authoredPower_value_eq, lowerCoefficients, upperCoefficients,
    analysisValue_scale, Rat.cast_sub, Rat.cast_one] using h

theorem lower_row_endpoint_power_enclosures {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    EndpointPowerEnclosures (analysisValue Rows.loP x) (analysisValue Rows.loL x)
      (analysisValue Rows.loB x) (analysisValue MainRows.loTLo x) (analysisValue MainRows.loTU x)
      (analysisValue MainRows.loTD x) (analysisValue MainRows.loTHi x)
      (analysisValue MainRows.loWLo x) (analysisValue MainRows.loWU x)
      (analysisValue MainRows.loWD x) (analysisValue MainRows.loWHi x) := by
  have htlo := literal_enclosure (Certificates.Power.LoTlo.enclosure hx)
  have hthi := literal_enclosure (Certificates.Power.LoThi.enclosure hx)
  have hwlo := literal_enclosure (Certificates.Power.LoWlo.enclosure hx)
  have hwhi := literal_enclosure (Certificates.Power.LoWhi.enclosure hx)
  constructor
  · simpa only [MainRows.loTLo, authoredPowerBase, authoredPowerExponent] using htlo.1
  · simpa only [MainRows.loTU, authoredPowerBase, authoredPowerExponent] using htlo.2
  · simpa only [MainRows.loTD, authoredPowerBase, authoredPowerExponent] using hthi.1
  · simpa only [MainRows.loTHi, authoredPowerBase, authoredPowerExponent] using hthi.2
  · simpa only [MainRows.loWLo, MainRows.loTLo, authoredPowerBase, authoredPowerExponent] using hwlo.1
  · simpa only [MainRows.loWU, MainRows.loTLo, authoredPowerBase, authoredPowerExponent] using hwlo.2
  · simpa only [MainRows.loWD, MainRows.loTHi, authoredPowerBase, authoredPowerExponent] using hwhi.1
  · simpa only [MainRows.loWHi, MainRows.loTHi, authoredPowerBase, authoredPowerExponent] using hwhi.2

theorem upper_row_endpoint_power_enclosures {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    EndpointPowerEnclosures (analysisValue Rows.upP x) (analysisValue Rows.upL x)
      (analysisValue Rows.upB x) (analysisValue MainRows.upTLo x) (analysisValue MainRows.upTU x)
      (analysisValue MainRows.upTD x) (analysisValue MainRows.upTHi x)
      (analysisValue MainRows.upWLo x) (analysisValue MainRows.upWU x)
      (analysisValue MainRows.upWD x) (analysisValue MainRows.upWHi x) := by
  have htlo := literal_enclosure (Certificates.Power.UpTlo.enclosure hx)
  have hthi := literal_enclosure (Certificates.Power.UpThi.enclosure hx)
  have hwlo := literal_enclosure (Certificates.Power.UpWlo.enclosure hx)
  have hwhi := literal_enclosure (Certificates.Power.UpWhi.enclosure hx)
  constructor
  · simpa only [MainRows.upTLo, authoredPowerBase, authoredPowerExponent] using htlo.1
  · simpa only [MainRows.upTU, authoredPowerBase, authoredPowerExponent] using htlo.2
  · simpa only [MainRows.upTD, authoredPowerBase, authoredPowerExponent] using hthi.1
  · simpa only [MainRows.upTHi, authoredPowerBase, authoredPowerExponent] using hthi.2
  · simpa only [MainRows.upWLo, MainRows.upTLo, authoredPowerBase, authoredPowerExponent] using hwlo.1
  · simpa only [MainRows.upWU, MainRows.upTLo, authoredPowerBase, authoredPowerExponent] using hwlo.2
  · simpa only [MainRows.upWD, MainRows.upTHi, authoredPowerBase, authoredPowerExponent] using hwhi.1
  · simpa only [MainRows.upWHi, MainRows.upTHi, authoredPowerBase, authoredPowerExponent] using hwhi.2

end HlawkaSchatten.AboveExponent.Uniform
