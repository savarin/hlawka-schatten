/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Adapters.RowAlignmentReserve
public import HlawkaSchatten.AboveExponent.Uniform.Adapters.SharpPhysicalDomains
public import HlawkaSchatten.AboveExponent.Uniform.Trial.RowParameterBindings
public import HlawkaSchatten.AboveExponent.Comparison.UnitAlignmentLower

/-! Actual signed inputs have nonnegative alignment and a strictly positive closing bracket.
No legacy reference binding or selected minimizing branch is used. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

theorem scalar_trial_alignment_lower {p r : ℝ} (hp : 2 < p)
    (hr : 0 < r) (hr15 : r ≤ 3 / 20) (X : SharpTriple p)
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i m, m ≠ i → 0 ≤ X.inputs i m) :
    3 * (scalarReferenceA p / (1 + 2 * r)) * scalarTrialParameter r - 1 ≤
      comparisonAlignment p X (cyclicReference p (scalarTrialParameter r)) := by
  let t := scalarTrialParameter r
  let c := scalarReferenceA p / (1 + 2 * r)
  have hp0 : 0 < p := by linarith only [hp]
  have ht : 0 < t := (scalarTrial_positive (p := p) hr.le hr15).1
  have ht1 : t ≤ 1 := by dsimp only [t, scalarTrialParameter]; linarith only [hr]
  have hh : 0 < 1 + 2 * r := by linarith only [hr]
  have ha : 0 < scalarReferenceA p := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < c := div_pos ha hh
  have hd : 0 ≤ t * c := mul_nonneg ht.le hc.le
  have hdu : t * c ≤ c := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hc.le
  have hscale : cyclicReferenceScale p t = c := by
    dsimp only [c, cyclicReferenceScale, t, scalarTrialParameter]
    rw [scalarReferenceA_inverse]
    rw [show 2 - (1 - 2 * r) = 1 + 2 * r by ring]
    have hg : (3 : ℝ) ^ (1 / p) ≠ 0 :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne'
    field_simp [hg, hh.ne']
    <;> ring
  have href (i m : Fin 3) : cyclicReference p t i m = projectionStar c (t * c) i m := by
    simp only [cyclicReference, hscale, projectionStar]
    by_cases hm : m = i
    · rw [if_pos hm, if_pos hm.symm]
      ring
    · rw [if_neg hm, if_neg (Ne.symm hm), mul_one]
  have hrow (i : Fin 3) : t * c ≤
      ∑ m, powerGradient p (X.inputs i m / lpNorm p (X.inputs i)) * cyclicReference p t i m := by
    let U := fun m => X.inputs i m / lpNorm p (X.inputs i)
    have hU : powerSum p U = 1 := sharp_input_unit_powerSum hp0 X i
    have hUd : U i ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hdiag i) (X.input_pos i).le
    have hUo (m : Fin 3) (hm : m ≠ i) : 0 ≤ U m :=
      div_nonneg (hoff i m hm) (X.input_pos i).le
    simpa only [U, href] using unit_signed_support_lower hp hd hdu U hU i hUd hUo
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hnorm := cyclicReference_norms hp (scalarReference_parameter_mem hr hr15)
  have hY : 0 < lpNorm p (stationarityTotal (cyclicReference p t)) := by
    rw [hnorm.2.2.2.2.1]
    norm_num
  have hX : 0 < lpNorm p (stationarityTotal X.inputs) := by rw [X.total_one]; norm_num
  have htotal := normSupportDefect_nonneg hp (stationarityTotal (cyclicReference p t))
    (stationarityTotal X.inputs) hY hX
  rw [normSupportDefect, hnorm.2.2.2.2.1, X.total_one] at htotal
  simp only [div_one] at htotal
  change 3 * c * t - 1 ≤ comparisonAlignment p X (cyclicReference p t)
  unfold comparisonAlignment
  simp only [Fin.sum_univ_three] at hsum htotal ⊢
  linarith only [hsum, htotal]

theorem scalar_trial_alignment_nonnegative {p r : ℝ} (hp : 2 < p)
    (hr : 0 < r) (hr15 : r ≤ 3 / 20) (X : SharpTriple p)
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hreserve : 1 + 2 * r < 3 * scalarReferenceA p * scalarTrialParameter r) :
    0 ≤ comparisonAlignment p X (cyclicReference p (scalarTrialParameter r)) := by
  have hh : 0 < 1 + 2 * r := by linarith only [hr]
  have hdiv : 1 < 3 * scalarReferenceA p * scalarTrialParameter r / (1 + 2 * r) :=
    (lt_div_iff₀ hh).mpr (by simpa only [one_mul] using hreserve)
  have heq : 3 * (scalarReferenceA p / (1 + 2 * r)) * scalarTrialParameter r =
      3 * scalarReferenceA p * scalarTrialParameter r / (1 + 2 * r) := by ring
  have h := scalar_trial_alignment_lower hp hr hr15 X hdiag hoff
  rw [heq] at h
  linarith only [h, hdiv]

theorem scalar_trial_closing_positive {p r theta : ℝ} (hp : 2 < p)
    (hr : 0 < r) (hr15 : r ≤ 3 / 20) (X : SharpTriple p)
    (hfloor : ∀ i, (19 / 50 : ℝ) ≤ lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (htheta : 0 ≤ theta)
    (hreserve : 1 + 2 * r < 3 * scalarReferenceA p * scalarTrialParameter r) :
    0 < inputSizeSum (lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1 +
      theta * comparisonAlignment p X (cyclicReference p (scalarTrialParameter r)) := by
  have halign := scalar_trial_alignment_nonnegative hp hr hr15 X hdiag hoff hreserve
  have hmul := mul_nonneg htheta halign
  have h0 := hfloor 0
  have h1 := hfloor 1
  have h2 := hfloor 2
  unfold inputSizeSum
  linarith only [h0, h1, h2, hmul]

theorem lower_trial_closing_positive {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x)
      (analysisValue Rows.loB x)) (X : SharpTriple (analysisValue Rows.loP x))
    (hfloor : ∀ i, (19 / 50 : ℝ) ≤ lpNorm (analysisValue Rows.loP x) (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i m, m ≠ i → 0 ≤ X.inputs i m) :
    0 < inputSizeSum (lpNorm (analysisValue Rows.loP x)) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1 +
      scalarReferenceTheta (analysisValue Rows.loP x) d.root (analysisValue MainRows.loV x) *
        comparisonAlignment (analysisValue Rows.loP x) X
          (cyclicReference (analysisValue Rows.loP x) (scalarTrialParameter d.root)) := by
  have hp : 2 < analysisValue Rows.loP x := by rw [lower_row_exponent]; linarith only [hx.1]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hu : 0 < scalarReferenceU (analysisValue Rows.loP x) d.root :=
    Real.rpow_pos_of_pos (scalarTrial_positive (p := analysisValue Rows.loP x) d.root_pos.le hr15).2.1 _
  have ha : 0 < scalarReferenceA (analysisValue Rows.loP x) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hh : 0 < 1 + 2 * d.root := by linarith only [d.root_pos]
  have ht : 0 ≤ scalarReferenceTheta (analysisValue Rows.loP x) d.root (analysisValue MainRows.loV x) := by
    dsimp only [scalarReferenceTheta]
    exact (mul_pos (mul_pos (lower_main_row_parameters_positive hx).1 hh) (div_pos hu ha)).le
  exact scalar_trial_closing_positive hp d.root_pos hr15 X hfloor hdiag hoff ht
    (lower_trial_alignment_reserve hx d)

theorem upper_trial_closing_positive {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x)
      (analysisValue Rows.upB x)) (X : SharpTriple (analysisValue Rows.upP x))
    (hfloor : ∀ i, (19 / 50 : ℝ) ≤ lpNorm (analysisValue Rows.upP x) (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hoff : ∀ i m, m ≠ i → 0 ≤ X.inputs i m) :
    0 < inputSizeSum (lpNorm (analysisValue Rows.upP x)) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1 +
      scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x) *
        comparisonAlignment (analysisValue Rows.upP x) X
          (cyclicReference (analysisValue Rows.upP x) (scalarTrialParameter d.root)) := by
  have hp : 2 < analysisValue Rows.upP x := by rw [upper_row_exponent]; linarith only [hx.1]
  have hr15 : d.root ≤ 3 / 20 := by linarith only [d.root_upper, d.upper_cap]
  have hu : 0 < scalarReferenceU (analysisValue Rows.upP x) d.root :=
    Real.rpow_pos_of_pos (scalarTrial_positive (p := analysisValue Rows.upP x) d.root_pos.le hr15).2.1 _
  have ha : 0 < scalarReferenceA (analysisValue Rows.upP x) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hh : 0 < 1 + 2 * d.root := by linarith only [d.root_pos]
  have ht : 0 ≤ scalarReferenceTheta (analysisValue Rows.upP x) d.root (analysisValue MainRows.upV x) := by
    dsimp only [scalarReferenceTheta]
    exact (mul_pos (mul_pos (upper_main_row_parameters_positive hx).1 hh) (div_pos hu ha)).le
  exact scalar_trial_closing_positive hp d.root_pos hr15 X hfloor hdiag hoff ht
    (upper_trial_alignment_reserve hx d)

end HlawkaSchatten.AboveExponent.Uniform
