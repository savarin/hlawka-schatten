/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.ReferenceUnit
public import HlawkaSchatten.AboveExponent.Comparison.Reflection
public import HlawkaSchatten.AboveExponent.Cyclic.ReferenceData

/-! # The checked normalized reference is the same physical cyclic competitor -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set

theorem normalized_reference_a (p tau mu : ℝ) :
    (normalizedModel p tau mu).a = 1/(3 : ℝ)^(1/p) := by
  have hroot : 0 < (3 : ℝ)^(1/p) := Real.rpow_pos_of_pos (by norm_num) _
  apply (eq_div_iff hroot.ne').mpr
  change (3 : ℝ)^(-1/p)*(3 : ℝ)^(1/p) = 1
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    show (-1/p)+(1/p) = (0 : ℝ) by ring, Real.rpow_zero]

theorem normalized_reference_scale {p tau mu : ℝ} (ht0 : 0 < tau) (ht2 : tau < 2) :
    (normalizedModel p tau mu).nStar*(normalizedModel p tau mu).u = cyclicReferenceScale p tau := by
  have hu : 0 < (2+tau^p)^(-1/p) := Real.rpow_pos_of_pos (by positivity) _
  have hroot : 0 < (3 : ℝ)^(1/p) := Real.rpow_pos_of_pos (by norm_num) _
  have ha := normalized_reference_a p tau mu
  change (3 : ℝ)^(-1/p) = 1/(3 : ℝ)^(1/p) at ha
  change ((3 : ℝ)^(-1/p)/((2-tau)*(2+tau^p)^(-1/p)))*(2+tau^p)^(-1/p) =
    1/((3 : ℝ)^(1/p)*(2-tau))
  rw [ha]
  field_simp [hu.ne', hroot.ne', (sub_pos.mpr ht2).ne']
  <;> ring

theorem normalized_reference_rows {p tau mu : ℝ} (ht0 : 0 < tau) (ht2 : tau < 2) (i : Fin 3) :
    (normalizedModel p tau mu).nStar •
      projectionStar (normalizedModel p tau mu).u (normalizedModel p tau mu).d i =
        cyclicReference p tau i := by
  have hs := normalized_reference_scale (p := p) (mu := mu) ht0 ht2
  ext m
  change (normalizedModel p tau mu).nStar*
    (if m=i then -(normalizedModel p tau mu).d else (normalizedModel p tau mu).u) =
      cyclicReferenceScale p tau*(if i=m then -tau else 1)
  by_cases hm : m=i
  · rw [if_pos hm, if_pos hm.symm]
    change (normalizedModel p tau mu).nStar*(-(tau*(normalizedModel p tau mu).u)) = _
    calc
      _ = -tau*((normalizedModel p tau mu).nStar*(normalizedModel p tau mu).u) := by ring
      _ = _ := by rw [hs]; ring
  · rw [if_neg hm, if_neg (Ne.symm hm), mul_one]
    exact hs

theorem normalized_reference_total {p tau mu : ℝ} (hp : 2 < p)
    (ht : tau ∈ Ioo (1/2 : ℝ) 1) :
    stationarityTotal (cyclicReference p tau) = fun _m : Fin 3 => (normalizedModel p tau mu).a := by
  have hh := (cyclicReference_norms hp ht).2.2.2.1
  rw [hh]
  ext m
  exact (normalized_reference_a p tau mu).symm

theorem normalized_reference_input_length {p tau mu : ℝ} (hp : 2 < p)
    (ht : tau ∈ Ioo (1/2 : ℝ) 1) :
    (normalizedModel p tau mu).nStar = cyclicReferenceInputLength p tau := by
  have ht0 : 0 < tau := by linarith only [ht.1]
  have ht2 : tau < 2 := by linarith only [ht.2]
  let cy := normalizedModel p tau mu
  let Y := projectionStar cy.u cy.d (0 : Fin 3)
  have hY : reflectCoordinate 0 Y = positiveReferenceUnit p tau 0 := by
    ext m
    by_cases hm : m=0 <;>
      simp [reflectCoordinate, Y, cy, projectionStar, positiveReferenceUnit, normalizedModel, hm]
  have hunit : lpNorm p Y = 1 := by
    rw [← reflectCoordinate_norm p 0 Y, hY]
    change powerSum p (positiveReferenceUnit p tau 0)^(1/p) = 1
    rw [(positiveReferenceUnit_data (by linarith only [hp] : 0 < p) ht0 ht.2.le 0).2.1,
      Real.one_rpow]
  have hnstar : 0 < cy.nStar := by
    change 0 < (3 : ℝ)^(-1/p)/((2-tau)*(2+tau^p)^(-1/p))
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (by linarith only [ht.2]) (Real.rpow_pos_of_pos (by positivity) _))
  have hn : lpNorm p (cy.nStar • Y) = cy.nStar := by
    rw [lpNorm_smul (by linarith only [hp] : 0 < p), hunit, abs_of_pos hnstar, mul_one]
  rw [normalized_reference_rows (p := p) (mu := mu) ht0 ht2 0] at hn
  exact hn.symm.trans ((cyclicReference_norms hp ht).2.2.2.2.2.1 0)

end HlawkaSchatten.AboveExponent
