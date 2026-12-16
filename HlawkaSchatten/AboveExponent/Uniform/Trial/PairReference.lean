/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Trial.SignedReference
public import HlawkaSchatten.AboveExponent.Comparison.CyclicCoordinates
public import HlawkaSchatten.AboveExponent.Comparison.LargePairVectors

/-! The same scalar trial determines the actual complementary pair, without a legacy template. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

noncomputable def scalarPairUnit (p r : ℝ) (i j : Fin 3) : ℝ :=
  if j = i then scalarReferenceC p r else r * scalarReferenceC p r
noncomputable def scalarPairLength (p r : ℝ) : ℝ :=
  2 * scalarReferenceA p / ((1 + 2 * r) * scalarReferenceC p r)

theorem scalarPairReference_positive {p r : ℝ} (hr : 0 ≤ r) : 0 < scalarReferenceC p r :=
  Real.rpow_pos_of_pos (by dsimp only [scalarPairBase]; positivity) _

theorem scalarPairLength_positive {p r : ℝ} (hr : 0 ≤ r) : 0 < scalarPairLength p r := by
  have ha : 0 < scalarReferenceA p := Real.rpow_pos_of_pos (by norm_num) _
  exact div_pos (mul_pos (by norm_num) ha)
    (mul_pos (by linarith only [hr]) (scalarPairReference_positive hr))

theorem scalarPairLength_scale {p r : ℝ} (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) :
    scalarPairLength p r * scalarReferenceC p r =
      2 * cyclicReferenceScale p (scalarTrialParameter r) := by
  have hC := scalarPairReference_positive (p := p) hr0
  have hh : 0 < 1 + 2 * r := by linarith only [hr0]
  have hroot : 0 < (3 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
  dsimp only [scalarPairLength, cyclicReferenceScale]
  rw [scalarReferenceA_inverse]
  dsimp only [scalarTrialParameter]
  have he : (2 : ℝ) - (1 - 2 * r) = 1 + 2 * r := by ring
  rw [he]
  field_simp [hC.ne', hh.ne', hroot.ne']
  <;> ring

theorem scalarSignedReference_pair_rows {p r : ℝ} (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20)
    (i : Fin 3) :
    stationarityPair (cyclicReference p (scalarTrialParameter r)) i =
      scalarPairLength p r • scalarPairUnit p r i := by
  have hs := scalarPairLength_scale (p := p) hr0 hr15
  have ho : scalarPairLength p r * (r * scalarReferenceC p r) =
      (1 - scalarTrialParameter r) * cyclicReferenceScale p (scalarTrialParameter r) := by
    calc
      _ = r * (scalarPairLength p r * scalarReferenceC p r) := by ring
      _ = _ := by rw [hs]; dsimp only [scalarTrialParameter]; ring
  fin_cases i <;> ext j <;> fin_cases j <;>
    norm_num [stationarityPair, stationarityTotal, cyclicReference, scalarPairUnit, Fin.sum_univ_three,
      Pi.smul_apply, smul_eq_mul] <;> nlinarith only [hs, ho]

theorem scalarPairUnit_cyclic_coordinates (p r : ℝ) (i : Fin 3) :
    cyclicCoordinates i (scalarPairUnit p r i) = largePairReference r (scalarReferenceC p r) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicCoordinates, scalarPairUnit, projectionNext, projectionPrev, largePairReference]

theorem scalarPairUnit_norm {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (i : Fin 3) :
    lpNorm p (scalarPairUnit p r i) = 1 := by
  rw [← cyclicCoordinates_norm p i, scalarPairUnit_cyclic_coordinates]
  exact largePairReference_norm hp hr rfl

theorem scalarPairLength_cyclic {p r : ℝ} (hp : 2 < p) (hr : 0 < r) (hr15 : r ≤ 3 / 20) :
    scalarPairLength p r = cyclicReferencePairLength p (scalarTrialParameter r) := by
  have hp0 : 0 < p := by linarith only [hp]
  have hm := scalarPairLength_positive (p := p) hr.le
  have he : lpNorm p (stationarityPair (cyclicReference p (scalarTrialParameter r)) 0) =
      scalarPairLength p r := by
    rw [scalarSignedReference_pair_rows hr.le hr15 0, lpNorm_smul hp0,
      scalarPairUnit_norm hp0 hr.le 0, abs_of_pos hm, mul_one]
  exact he.symm.trans ((cyclicReference_norms hp (scalarReference_parameter_mem hr hr15)).2.2.2.2.2.2 0)

/-- The physical pair length pays the exact common energy coefficient, with no loss of a factor two. -/
theorem scalarPair_energy_coefficient {p r v z : ℝ}
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20) (hz : 0 < z) :
    4 * v / (z * scalarReferenceC p r * scalarPairLength p r) =
      4 * scalarReferenceTheta p r v * (1 / (2 * (scalarReferenceU p r * z))) := by
  have hpos := scalarTrial_positive (p := p) hr0 hr15
  have hu : 0 < scalarReferenceU p r := Real.rpow_pos_of_pos hpos.2.1 _
  have hC := scalarPairReference_positive (p := p) hr0
  have ha : 0 < scalarReferenceA p := Real.rpow_pos_of_pos (by norm_num) _
  have hh : 0 < 1 + 2 * r := by linarith only [hr0]
  dsimp only [scalarPairLength, scalarReferenceTheta]
  field_simp [hz.ne', hu.ne', hC.ne', ha.ne', hh.ne']
  <;> ring

end HlawkaSchatten.AboveExponent.Uniform
