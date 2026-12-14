/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairChart

/-! # Actual forward and reverse large-pair response functions

The numerators are the unseparated expressions in the endpoint argument.
Their parameters stay fixed during differentiation in the off-axis norm.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def largePairH (p r C T : ℝ) : ℝ :=
  (1 - C ^ (p - 1) * (largePairB p T + r ^ (p - 1) * T)) / T ^ p

noncomputable def largePairR (p r C κ T : ℝ) : ℝ :=
  (1 - C * largePairB p T ^ (p - 1) - κ * r * C * T ^ (p - 1)) / T ^ p

noncomputable def largePairN (p r C T : ℝ) : ℝ :=
  T * deriv (largePairH p r C) T / largePairH p r C T

noncomputable def largePairM (p r C κ T : ℝ) : ℝ :=
  T * deriv (largePairR p r C κ) T / largePairR p r C κ T

/-- Differentiating the actual forward response uses no derivative hypothesis. -/
theorem hasDerivAt_largePairH {p r C T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    HasDerivAt (largePairH p r C)
      (((-C ^ (p - 1) *
          (-T ^ (p - 1) * (1 - T ^ p) ^ (1 / p - 1) + r ^ (p - 1))) * T ^ p -
          (1 - C ^ (p - 1) * (largePairB p T + r ^ (p - 1) * T)) *
            (p * T ^ (p - 1))) / (T ^ p) ^ 2) T := by
  have hb := hasDerivAt_largePairB hp hT hT1
  have hnum := (hasDerivAt_const T (1 : ℝ)).sub
    ((hb.add ((hasDerivAt_id T).const_mul (r ^ (p - 1)))).const_mul (C ^ (p - 1)))
  have hden := (hasDerivAt_id T).rpow_const (p := p) (Or.inl hT.ne')
  have hh := hnum.div hden (Real.rpow_pos_of_pos hT p).ne'
  convert! hh using 1 <;> (try dsimp [largePairH]) <;> ring

/-- Differentiating the actual reverse response retains every signed parameter. -/
theorem hasDerivAt_largePairR {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    HasDerivAt (largePairR p r C κ)
      (((-C * ((-T ^ (p - 1) * (1 - T ^ p) ^ (1 / p - 1)) *
          (p - 1) * largePairB p T ^ (p - 1 - 1)) -
          κ * r * C * ((p - 1) * T ^ (p - 1 - 1))) * T ^ p -
          (1 - C * largePairB p T ^ (p - 1) - κ * r * C * T ^ (p - 1)) *
            (p * T ^ (p - 1))) / (T ^ p) ^ 2) T := by
  have hb := (hasDerivAt_largePairB hp hT hT1).rpow_const
    (p := p - 1) (Or.inl (largePairB_pos hp hT hT1).ne')
  have hs := (hasDerivAt_id T).rpow_const (p := p - 1) (Or.inl hT.ne')
  have hnum := ((hasDerivAt_const T (1 : ℝ)).sub (hb.const_mul C)).sub
    (hs.const_mul (κ * r * C))
  have hden := (hasDerivAt_id T).rpow_const (p := p) (Or.inl hT.ne')
  have hh := hnum.div hden (Real.rpow_pos_of_pos hT p).ne'
  convert! hh using 1 <;> (try dsimp [largePairR]) <;> ring

end HlawkaSchatten.AboveExponent
