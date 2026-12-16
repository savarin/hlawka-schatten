/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.ReferenceVectors
public import HlawkaSchatten.AboveExponent.Comparison.Reflection
public import HlawkaSchatten.AboveExponent.Cyclic.ReferenceData

/-! The signed reference is the same physical cyclic trial, without a legacy template import. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

noncomputable def scalarSignedInputUnit (p r : ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  reflectCoordinate i (scalarInputUnit p r i)

theorem scalarSignedInputUnit_coordinate (p r : ℝ) (i j : Fin 3) :
    scalarSignedInputUnit p r i j =
      if j = i then -(scalarTrialParameter r * scalarReferenceU p r) else scalarReferenceU p r := by
  by_cases hj : j = i <;> simp [scalarSignedInputUnit, scalarInputUnit, reflectCoordinate, hj]

theorem scalarReferenceA_inverse (p : ℝ) : scalarReferenceA p = 1 / (3 : ℝ) ^ (1 / p) := by
  simp only [scalarReferenceA, neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), one_div]

theorem scalarInputLength_scale {p r : ℝ} (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarInputLength p r * scalarReferenceU p r = cyclicReferenceScale p (scalarTrialParameter r) := by
  have hu : 0 < scalarReferenceU p r :=
    Real.rpow_pos_of_pos (scalarTrial_positive (p := p) hr0 hr15).2.1 _
  have hh : 0 < 1 + 2 * r := by linarith only [hr0]
  have hc : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  dsimp only [scalarInputLength, cyclicReferenceScale]
  rw [scalarReferenceA_inverse]
  dsimp only [scalarTrialParameter]
  have he : (2 : ℝ) - (1 - 2 * r) = 1 + 2 * r := by ring
  rw [he]
  field_simp [hu.ne', hh.ne', hc.ne']
  <;> ring

theorem scalarSignedReference_rows {p r : ℝ} (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) (i : Fin 3) :
    scalarInputLength p r • scalarSignedInputUnit p r i = cyclicReference p (scalarTrialParameter r) i := by
  have hs := scalarInputLength_scale (p := p) hr0 hr15
  ext j
  change scalarInputLength p r * scalarSignedInputUnit p r i j =
    cyclicReferenceScale p (scalarTrialParameter r) * (if i = j then -scalarTrialParameter r else 1)
  rw [scalarSignedInputUnit_coordinate]
  by_cases hj : j = i
  · rw [if_pos hj, if_pos hj.symm]
    calc
      _ = -scalarTrialParameter r * (scalarInputLength p r * scalarReferenceU p r) := by ring
      _ = _ := by rw [hs]; ring
  · rw [if_neg hj, if_neg (Ne.symm hj), mul_one]
    exact hs

theorem scalarSignedInputUnit_powerSum {p r : ℝ} (hp : 1 < p)
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) (i : Fin 3) :
    powerSum p (scalarSignedInputUnit p r i) = 1 := by
  rw [scalarSignedInputUnit, reflectCoordinate_powerSum]
  exact scalarInputUnit_powerSum hp hr0 hr15 i

theorem scalarReference_parameter_mem {r : ℝ} (hr : 0 < r) (hr15 : r ≤ 3 / 20) :
    scalarTrialParameter r ∈ Ioo (1 / 2 : ℝ) 1 := by
  dsimp only [scalarTrialParameter]
  constructor <;> linarith only [hr, hr15]

theorem scalarSignedReference_total {p r : ℝ} (hp : 2 < p) (hr : 0 < r) (hr15 : r ≤ 3 / 20) :
    stationarityTotal (cyclicReference p (scalarTrialParameter r)) = scalarTotalUnit p := by
  rw [(cyclicReference_norms hp (scalarReference_parameter_mem hr hr15)).2.2.2.1]
  ext j
  exact (scalarReferenceA_inverse p).symm

theorem scalarInputLength_cyclic {p r : ℝ} (hp : 2 < p) (hr : 0 < r) (hr15 : r ≤ 3 / 20) :
    scalarInputLength p r = cyclicReferenceInputLength p (scalarTrialParameter r) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hm := scalarInputLength_positive (p := p) hr.le hr15
  have hunit : lpNorm p (scalarSignedInputUnit p r 0) = 1 := by
    change powerSum p (scalarSignedInputUnit p r 0) ^ (1 / p) = 1
    rw [scalarSignedInputUnit_powerSum (by linarith only [hp]) hr.le hr15 0, Real.one_rpow]
  have hn : lpNorm p (scalarInputLength p r • scalarSignedInputUnit p r 0) = scalarInputLength p r := by
    rw [lpNorm_smul hp0, hunit, abs_of_pos hm, mul_one]
  rw [scalarSignedReference_rows hr.le hr15 0] at hn
  exact hn.symm.trans ((cyclicReference_norms hp (scalarReference_parameter_mem hr hr15)).2.2.2.2.2.1 0)

end HlawkaSchatten.AboveExponent.Uniform
