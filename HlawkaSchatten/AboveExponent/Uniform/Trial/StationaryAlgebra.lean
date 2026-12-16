/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Scalar elimination on one selected root, before actual cyclic powers are bound to these values. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

noncomputable def stationaryInputCoefficient (u c T R : ℝ) : ℝ :=
  c * (1 - R) / ((1 + T) * u)

noncomputable def stationaryTotalCoefficient (a c T R : ℝ) : ℝ :=
  c * (T + (2 + T) * R) / ((1 + T) * a)

noncomputable def stationaryScalarPhi (T R W D : ℝ) : ℝ :=
  (1 - W) * (1 - R) / (1 + T) - R + D - 1

/-- At the actual values, `a,u,c` are positive `(p-1)` powers, not the unpowered lengths. -/
theorem stationaryScalarPhi_identity {a u c T : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc : 0 < c) (hT : 0 < 1 + T) (R : ℝ) :
    stationaryScalarPhi T R (a / u) (2 * a / c) =
      (a / c) * (2 - stationaryInputCoefficient u c T R - stationaryTotalCoefficient a c T R) := by
  unfold stationaryScalarPhi stationaryInputCoefficient stationaryTotalCoefficient
  field_simp [ha.ne', hu.ne', hc.ne', hT.ne']
  <;> ring

theorem stationaryScalarPhi_zero_iff {a u c T R : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc : 0 < c) (hT : 0 < 1 + T) :
    stationaryScalarPhi T R (a / u) (2 * a / c) = 0 ↔
      stationaryInputCoefficient u c T R + stationaryTotalCoefficient a c T R = 2 := by
  rw [stationaryScalarPhi_identity ha hu hc hT]
  constructor
  · intro h
    have hz := (mul_eq_zero.mp h).resolve_left (div_pos ha hc).ne'
    linarith only [hz]
  · intro h
    rw [show 2 - stationaryInputCoefficient u c T R - stationaryTotalCoefficient a c T R = 0 by
      linarith only [h], mul_zero]

/-- Both scalar stationary equations are literal consequences of the coefficient definitions. -/
theorem stationaryScalar_equations {a u c T : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hT : 0 < 1 + T) (R : ℝ) :
    stationaryInputCoefficient u c T R * T * u -
      stationaryTotalCoefficient a c T R * a + 2 * R * c = 0 ∧
    stationaryInputCoefficient u c T R * u +
      stationaryTotalCoefficient a c T R * a - (1 + R) * c = 0 := by
  unfold stationaryInputCoefficient stationaryTotalCoefficient
  constructor <;> field_simp [ha.ne', hu.ne', hT.ne'] <;> ring

/-- The strict weight order is retained, rather than inferred from a cost-zero assertion alone. -/
theorem stationaryScalar_weights {a u c T R : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hc : 0 < c) (hT : 0 < T)
    (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hPhi : stationaryScalarPhi T R (a / u) (2 * a / c) = 0)
    (hOrder : T + (2 + T) * R < (a / u) * (1 - R)) :
    0 < stationaryInputCoefficient u c T R ∧
      stationaryTotalCoefficient a c T R ∈ Ioo (0 : ℝ) 1 ∧
      stationaryInputCoefficient u c T R = 2 - stationaryTotalCoefficient a c T R := by
  have hTp : 0 < 1 + T := by linarith
  have hA : 0 < stationaryInputCoefficient u c T R :=
    div_pos (mul_pos hc (sub_pos.mpr hR1)) (mul_pos hTp hu)
  have hmu : 0 < stationaryTotalCoefficient a c T R := by
    apply div_pos _ (mul_pos hTp ha)
    apply mul_pos hc
    exact add_pos_of_pos_of_nonneg hT (mul_nonneg (by linarith) hR0)
  have hsum := (stationaryScalarPhi_zero_iff ha hu hc hTp).mp hPhi
  have hlt : stationaryTotalCoefficient a c T R < stationaryInputCoefficient u c T R := by
    have hs := mul_lt_mul_of_pos_right hOrder hu
    have he : ((a / u) * (1 - R)) * u = a * (1 - R) := by
      field_simp [hu.ne']
    rw [he] at hs
    have hm := mul_lt_mul_of_pos_left hs (mul_pos hc hTp)
    apply (div_lt_div_iff₀ (mul_pos hTp ha) (mul_pos hTp hu)).mpr
    convert hm using 1 <;> ring
  exact ⟨hA, ⟨hmu, by linarith only [hsum, hlt]⟩, by linarith only [hsum]⟩

end HlawkaSchatten.AboveExponent.Uniform
