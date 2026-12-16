/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.RowUnitPairProduct
public import HlawkaSchatten.AboveExponent.Reduction.SharpData

/-! Rotation binds the paid unit-pair product to the same actual complementary pair and its errors. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Data Set

private theorem actual_pair_normalized_unit {p : ℝ} (hp : 0 < p) (q : Fin 3 → ℝ)
    (hq : 0 < lpNorm p q) : powerSum p (fun j => q j / lpNorm p q) = 1 := by
  change (∑ j : Fin 3, |q j / lpNorm p q| ^ p) = 1
  simp only [abs_div, abs_of_pos hq, Real.div_rpow (abs_nonneg _) hq.le]
  rw [← Finset.sum_div]
  have hs : (∑ j : Fin 3, |q j| ^ p) = lpNorm p q ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp q).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hq p).ne']

theorem scalar_actual_pair_product {p r K V : ℝ} (hp : 0 < p)
    (hr : 0 ≤ r) (hr15 : r ≤ 3 / 20)
    (hproduct : ∀ (n : ℝ), 0 < n → ∀ (v : Fin 3 → ℝ), powerSum p v = 1 →
      0 < v 0 → pairOffNorm p v ≤ V →
      normSupportDefect p (n • v)
          (scalarPairLength p r • largePairReference r (scalarReferenceC p r)) ^ 2 ≤
        K * normSupportDefect p
          (scalarPairLength p r • largePairReference r (scalarReferenceC p r)) (n • v) *
            ((n * (v 1 - r * v 0)) ^ 2 + (n * (v 2 - r * v 0)) ^ 2))
    (X : SharpTriple p) (i : Fin 3) (hhead : 0 < stationarityPair X.inputs i i)
    (hTV : pairOffNorm p (cyclicCoordinates i
      (fun j => stationarityPair X.inputs i j / lpNorm p (stationarityPair X.inputs i))) ≤ V) :
    let Y := cyclicReference p (scalarTrialParameter r)
    normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i) ^ 2 ≤
      K * normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i) *
        (projectionPairError X.inputs r i (projectionNext i) ^ 2 +
          projectionPairError X.inputs r i (projectionPrev i) ^ 2) := by
  let q := stationarityPair X.inputs i
  let P := lpNorm p q
  let v := cyclicCoordinates i (fun j => q j / P)
  have hP : 0 < P := X.pair_pos i
  have hv : powerSum p v = 1 :=
    (cyclicCoordinates_powerSum p i _).trans (actual_pair_normalized_unit hp q hP)
  have hb : 0 < v 0 := by change 0 < q i / P; exact div_pos hhead hP
  have hact : P • v = cyclicCoordinates i q := by
    change P • cyclicCoordinates i (fun j => q j / P) = cyclicCoordinates i q
    rw [← cyclicCoordinates_smul]
    congr 1
    ext j
    change P * (q j / P) = q j
    field_simp [hP.ne']
  have href : scalarPairLength p r • largePairReference r (scalarReferenceC p r) =
      cyclicCoordinates i (stationarityPair (cyclicReference p (scalarTrialParameter r)) i) := by
    rw [scalarSignedReference_pair_rows hr hr15 i, cyclicCoordinates_smul,
      scalarPairUnit_cyclic_coordinates]
  have h0 : P * v 0 = q i := congrFun hact 0
  have h1 : P * v 1 = q (projectionNext i) := congrFun hact 1
  have h2 : P * v 2 = q (projectionPrev i) := congrFun hact 2
  have he1 : P * (v 1 - r * v 0) = projectionPairError X.inputs r i (projectionNext i) := by
    calc
      _ = P * v 1 - r * (P * v 0) := by ring
      _ = q (projectionNext i) - r * q i := by rw [h1, h0]
      _ = _ := rfl
  have he2 : P * (v 2 - r * v 0) = projectionPairError X.inputs r i (projectionPrev i) := by
    calc
      _ = P * v 2 - r * (P * v 0) := by ring
      _ = q (projectionPrev i) - r * q i := by rw [h2, h0]
      _ = _ := rfl
  have hs := hproduct P hP v hv hb hTV
  simpa only [hact, href, cyclicCoordinates_support, he1, he2] using hs

theorem lower_trial_actual_pair_product {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.loP x) (analysisValue Rows.loL x) (analysisValue Rows.loB x))
    (X : SharpTriple (analysisValue Rows.loP x)) (i : Fin 3)
    (hhead : 0 < stationarityPair X.inputs i i)
    (hTV : pairOffNorm (analysisValue Rows.loP x) (cyclicCoordinates i
      (fun j => stationarityPair X.inputs i j / lpNorm (analysisValue Rows.loP x) (stationarityPair X.inputs i))) ≤
        (17 / 25 : ℝ)) :
    let p := analysisValue Rows.loP x
    let theta := scalarReferenceTheta p d.root (analysisValue MainRows.loV x)
    let Z0 := 1 / (2 * (scalarReferenceU p d.root * analysisValue MainRows.loZ x))
    let Y := cyclicReference p (scalarTrialParameter d.root)
    normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i) ^ 2 ≤
      (4 * theta * Z0) * normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i) *
        (projectionPairError X.inputs d.root i (projectionNext i) ^ 2 +
          projectionPairError X.inputs d.root i (projectionPrev i) ^ 2) := by
  have hp0 : 0 < analysisValue Rows.loP x := by rw [lower_row_exponent x]; linarith only [hx.1]
  exact scalar_actual_pair_product hp0 d.root_pos.le
    (by linarith only [d.root_upper, d.upper_cap]) (lower_trial_unit_pair_product hx d)
    X i hhead hTV

theorem upper_trial_actual_pair_product {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x))
    (X : SharpTriple (analysisValue Rows.upP x)) (i : Fin 3)
    (hhead : 0 < stationarityPair X.inputs i i)
    (hTV : pairOffNorm (analysisValue Rows.upP x) (cyclicCoordinates i
      (fun j => stationarityPair X.inputs i j / lpNorm (analysisValue Rows.upP x) (stationarityPair X.inputs i))) ≤
        (17 / 25 : ℝ)) :
    let p := analysisValue Rows.upP x
    let theta := scalarReferenceTheta p d.root (analysisValue MainRows.upV x)
    let Z0 := 1 / (2 * (scalarReferenceU p d.root * analysisValue MainRows.upZ x))
    let Y := cyclicReference p (scalarTrialParameter d.root)
    normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i) ^ 2 ≤
      (4 * theta * Z0) * normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i) *
        (projectionPairError X.inputs d.root i (projectionNext i) ^ 2 +
          projectionPairError X.inputs d.root i (projectionPrev i) ^ 2) := by
  have hp0 : 0 < analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  exact scalar_actual_pair_product hp0 d.root_pos.le
    (by linarith only [d.root_upper, d.upper_cap]) (upper_trial_unit_pair_product hx d)
    X i hhead hTV

theorem upper_trial_actual_pair_product_at_seventy {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hxA : (8 / 25 : ℝ) ≤ x)
    (d : BracketedTrial (analysisValue Rows.upP x) (analysisValue Rows.upL x) (analysisValue Rows.upB x))
    (X : SharpTriple (analysisValue Rows.upP x)) (i : Fin 3)
    (hhead : 0 < stationarityPair X.inputs i i)
    (hTV : pairOffNorm (analysisValue Rows.upP x) (cyclicCoordinates i
      (fun j => stationarityPair X.inputs i j / lpNorm (analysisValue Rows.upP x) (stationarityPair X.inputs i))) ≤
        (7 / 10 : ℝ)) :
    let p := analysisValue Rows.upP x
    let theta := scalarReferenceTheta p d.root (analysisValue MainRows.upV x)
    let Z0 := 1 / (2 * (scalarReferenceU p d.root * analysisValue MainRows.upZ x))
    let Y := cyclicReference p (scalarTrialParameter d.root)
    normSupportDefect p (stationarityPair X.inputs i) (stationarityPair Y i) ^ 2 ≤
      (4 * theta * Z0) * normSupportDefect p (stationarityPair Y i) (stationarityPair X.inputs i) *
        (projectionPairError X.inputs d.root i (projectionNext i) ^ 2 +
          projectionPairError X.inputs d.root i (projectionPrev i) ^ 2) := by
  have hp0 : 0 < analysisValue Rows.upP x := by rw [upper_row_exponent x]; linarith only [hx.1]
  exact scalar_actual_pair_product hp0 d.root_pos.le
    (by linarith only [d.root_upper, d.upper_cap]) (upper_trial_unit_pair_product_at_seventy hx hxA d)
    X i hhead hTV

end HlawkaSchatten.AboveExponent.Uniform
