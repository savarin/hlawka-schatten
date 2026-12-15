/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.InversePowerRectangle
public import HlawkaSchatten.AboveExponent.UpperRay.Q3FixedAnchors
/-! # Original Q3 score comparisons on their entire closed rectangles -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem q3LowerPairScore_as_inverse (V t : ℝ) :
    q3LowerPairScore V t = inversePowerScore (-(13/4:ℝ))
      (1+(upperRayTangentValue (17/4:ℝ) (12/25:ℝ)+
        upperRayTangentValue (17/4:ℝ) (4/5:ℝ)-1-(17/4:ℝ)*(639/1000:ℝ)*(4/5:ℝ))/(34/25:ℝ))
      (-1+(upperRayTangentValue (17/4:ℝ) (4/5:ℝ)-
        upperRayTangentValue (17/4:ℝ) (12/25:ℝ))/(34/25:ℝ)+(87/100:ℝ))
      ((17/4:ℝ)*(639/1000:ℝ)*(4/5:ℝ)/(34/25:ℝ)-(7/5:ℝ)) (25/34:ℝ) V t := by
  norm_num [q3LowerPairScore,upperRayTangentRemainder,inversePowerScore]
  <;> ring

theorem q3UpperPairScore_as_inverse (V t : ℝ) :
    q3UpperPairScore V t = inversePowerScore (-(13/4:ℝ))
      (1+(upperRayTangentValue (17/4:ℝ) (17/20:ℝ)+
        upperRayTangentValue (17/4:ℝ) (11/20:ℝ)-1-(17/4:ℝ)*(639/1000:ℝ)*(17/20:ℝ))/(51/40:ℝ))
      ((upperRayTangentValue (17/4:ℝ) (11/20:ℝ)-
        upperRayTangentValue (17/4:ℝ) (17/20:ℝ))/(51/40:ℝ)+(53/500:ℝ))
      ((17/4:ℝ)*(639/1000:ℝ)*(17/20:ℝ)/(51/40:ℝ)-(7/5:ℝ)) (40/51:ℝ) V t := by
  norm_num [q3UpperPairScore,upperRayTangentRemainder,inversePowerScore]
  <;> ring

/-- The original first tangent is checked on ALL V in [1.66,3] and t in [0,1]. -/
theorem q3LowerPairScore_nonneg {V t : ℝ} (hV : V∈Icc (83/50:ℝ) 3)
    (ht : t∈Icc (0:ℝ) 1) : 0 ≤ q3LowerPairScore V t := by
  rw [q3LowerPairScore_as_inverse]
  apply inversePowerScore_rectangle_nonneg (by norm_num) (by norm_num) (by norm_num) hV ht
  · simpa only [←q3LowerPairScore_as_inverse,div_one] using q3_score8_corner000
  · simpa only [←q3LowerPairScore_as_inverse,div_one] using q3_score8_corner001
  · simpa only [←q3LowerPairScore_as_inverse,div_one] using q3_score8_corner002
  · simpa only [←q3LowerPairScore_as_inverse,div_one] using q3_score8_corner003

/-- The original second tangent is checked on ALL V in [1.66,2.11] and t in [0,1]. -/
theorem q3UpperPairScore_nonneg {V t : ℝ} (hV : V∈Icc (83/50:ℝ) (211/100:ℝ))
    (ht : t∈Icc (0:ℝ) 1) : 0 ≤ q3UpperPairScore V t := by
  rw [q3UpperPairScore_as_inverse]
  apply inversePowerScore_rectangle_nonneg (by norm_num) (by norm_num) (by norm_num) hV ht
  · simpa only [←q3UpperPairScore_as_inverse,div_one] using q3_score9_corner000
  · simpa only [←q3UpperPairScore_as_inverse,div_one] using q3_score9_corner001
  · simpa only [←q3UpperPairScore_as_inverse,div_one] using q3_score9_corner002
  · simpa only [←q3UpperPairScore_as_inverse,div_one] using q3_score9_corner003

end HlawkaSchatten.AboveExponent.UpperRay
