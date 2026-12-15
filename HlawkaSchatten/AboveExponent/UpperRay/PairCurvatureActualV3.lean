module

public import HlawkaSchatten.AboveExponent.UpperRay.PairCurvatureActualGeometry
public import HlawkaSchatten.AboveExponent.UpperRay.PairRowActualV2
public import HlawkaSchatten.AboveExponent.Comparison.SkewSupport

/-! Original Q7 actual pair support curvature and its ONE jointly budgeted row coefficient. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

private theorem pair_support_cyclic_sum (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ m, f m) = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

theorem pair_actual_normSupport_curvature {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p)
    (X : SharpTriple p) (hw : ∀ m, 0 < stationarityTotal X.inputs m)
    (hdiag : ∀ m, X.inputUnit m m ≤ 0)
    (hfloor : ∀ i m, i ≠ m → (5 / 8 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) ≤ X.inputUnit i m)
    (hhead : ∀ m, (116 / 125 : ℝ) ≤ X.pairUnit m m)
    (hg : ∀ i m, i ≠ m → -(11 / 25 : ℝ) ≤ X.pairUnit i m)
    (hoff : ∀ i m, i ≠ m → |X.pairUnit i m| ≤ (69 / 100 : ℝ))
    (htheta : ∀ m, -X.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal X.inputs m)
    (hH : ∀ i m, i ≠ m → (2 - sharpReciprocal p) * (X.inputUnit i m) ^ (p - 1) ≤ 1)
    (i : Fin 3) :
    let r := (1 - tau) / 2
    let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
    ∃ k : ℝ, 0 ≤ k ∧ k < (49 / 250 : ℝ) ∧
      k * (lpNorm p (X.inputs (projectionNext i)) + lpNorm p (X.inputs (projectionPrev i))) <
        (143 / 500 : ℝ) ∧
      normSupportDefect p (stationarityPair X.inputs i)
        (stationarityPair (cyclicReference p tau) i) / F ≤
          k * ((projectionPairError X.inputs r i (projectionNext i)) ^ 2 +
            (projectionPairError X.inputs r i (projectionPrev i)) ^ 2) := by
  let P := lpNorm p (stationarityPair X.inputs i)
  let b := X.pairUnit i i
  let v0 := X.pairUnit i (projectionNext i)
  let v1 := X.pairUnit i (projectionPrev i)
  let S := lpNorm p (X.inputs (projectionNext i)) + lpNorm p (X.inputs (projectionPrev i))
  let r := (1 - tau) / 2
  let C := 2 / cyclicB p tau
  let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
  let V := fun m => if m = i then C else r * C
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : 1 < p := by linarith only [hp]
  have hp2 : 2 < p := by linarith only [hp]
  have hi := cyclic_maximizer_interval hp ht hmax
  have hti : tau ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith only [hi.1], hi.2⟩
  have href := cyclicReference_norms hp2 hti
  have hRefPair : 0 < lpNorm p (stationarityPair (cyclicReference p tau) i) := by
    rw [href.2.2.2.2.2.2 i]
    exact href.2.2.1
  have heV : (fun m => stationarityPair (cyclicReference p tau) i m /
      lpNorm p (stationarityPair (cyclicReference p tau) i)) = V :=
    funext (fun m => curvature_reference_pair_unit hp hti i m)
  have hpar := cyclic_upper_ray_reference_bounds hp ht hmax
  change 0 < _ ∧ 0 < _ ∧ 0 < r ∧ r < (3 / 20 : ℝ) ∧ 0 < C ∧ C ≤ 1 at hpar
  have hr0 := hpar.2.2.1
  have hr1 := hpar.2.2.2.1.le
  have hC0 := hpar.2.2.2.2.1
  have hC1 := hpar.2.2.2.2.2
  have hrc : 0 < r * C := mul_pos hr0 hC0
  have hin : projectionNext i ≠ i := by fin_cases i <;> decide
  have hip : projectionPrev i ≠ i := by fin_cases i <;> decide
  have hunit := curvature_normalized_power_sum hp0 (stationarityPair (cyclicReference p tau) i) hRefPair
  rw [heV] at hunit
  unfold powerSum at hunit
  rw [pair_support_cyclic_sum (fun m => |V m| ^ p) i] at hunit
  simp only [V, ite_true, if_neg hin, if_neg hip, abs_of_pos hC0, abs_of_pos hrc] at hunit
  have hunit' : C ^ p + 2 * (r * C) ^ p = 1 := by linarith only [hunit]
  have hbase : (5 / 8 : ℝ) ≤ (5 / 8 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) := by
    have hs0 : 0 < p - 1 := by linarith only [hp]
    have hratio : (13 / 4 : ℝ) / (p - 1) ≤ 1 := (div_le_one hs0).mpr (by linarith only [hp])
    have h := Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num : (5 / 8 : ℝ) ≤ 1) hratio
    simpa only [Real.rpow_one] using h
  have h625 (j m : Fin 3) (hjm : j ≠ m) : (5 / 8 : ℝ) ≤ X.inputUnit j m :=
    hbase.trans (hfloor j m hjm)
  have hu (j m : Fin 3) (hjm : j ≠ m) : 0 ≤ X.inputUnit j m := by linarith only [h625 j m hjm]
  have hS : 0 ≤ S := add_nonneg (X.input_pos _).le (X.input_pos _).le
  have hb1 : b ≤ 1 := (le_abs_self _).trans (separation_pair_unit_abs_le_one hp X i i)
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith only [hhead i]
  have hfloorMass : (625 / 1000 : ℝ) * S ≤ b * P := by
    have h0 := mul_le_mul_of_nonneg_left (h625 (projectionNext i) i hin) (X.input_pos (projectionNext i)).le
    have h1 := mul_le_mul_of_nonneg_left (h625 (projectionPrev i) i hip) (X.input_pos (projectionPrev i)).le
    have hi0 : lpNorm p (X.inputs (projectionNext i)) * X.inputUnit (projectionNext i) i =
        X.inputs (projectionNext i) i := by
      unfold SharpTriple.inputUnit
      rw [mul_div_cancel₀ _ (X.input_pos _).ne']
    have hi1 : lpNorm p (X.inputs (projectionPrev i)) * X.inputUnit (projectionPrev i) i =
        X.inputs (projectionPrev i) i := by
      unfold SharpTriple.inputUnit
      rw [mul_div_cancel₀ _ (X.input_pos _).ne']
    have hbP : b * P = stationarityPair X.inputs i i := by
      dsimp only [b, P, SharpTriple.pairUnit]
      rw [div_mul_cancel₀ _ (X.pair_pos i).ne']
    have hraw : stationarityPair X.inputs i i = X.inputs (projectionNext i) i +
        X.inputs (projectionPrev i) i := by
      fin_cases i <;> simp [stationarityPair, stationarityTotal, Fin.sum_univ_three,
        projectionNext, projectionPrev] <;> ring
    dsimp only [S]
    nlinarith only [h0, h1, hi0, hi1, hbP, hraw]
  have hshort (hPshort : P ≤ (98 / 100 : ℝ)) :
      ∃ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ P = shortPairTableP j t ∧
        shortPairHeadFloor (shortPairTableR j t) ≤ b ∧
        |v0| ≤ shortPairTableR j t ∧ |v1| ≤ shortPairTableR j t := by
    have hPl := actual_upper_ray_pair_length_floor10 hp X i
    have hSum := actual_upper_ray_sum_gt hp X
    have hP0 : (57 / 100 : ℝ) ≤ P := by dsimp only [P]; linarith only [hPl, hSum]
    obtain ⟨j, t, ht, heP⟩ := short_pair_table_closed_cover ⟨hP0, hPshort⟩
    have hlocal := pair_actual_short_geometry hp X hw hdiag hu htheta hH hg
      (fun m => by linarith only [hhead m]) i j ht heP
    exact ⟨j, t, ht, heP, hlocal⟩
  obtain ⟨k, hk0, hk1, hkS, hpay⟩ := pair_actual_row_coefficient hp (X.pair_pos i) hS
    (hhead i) hb1 hfloorMass hC0 hC1 hr0.le hr1 hunit'
    (column_actual_pair_mass hp X i hb0) (hoff i (projectionNext i) (Ne.symm hin))
    (hoff i (projectionPrev i) (Ne.symm hip)) hshort
  change P * (1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1))) ≤
    F * k * (P ^ 2 * ((v0 - r * b) ^ 2 + (v1 - r * b) ^ 2)) at hpay
  have hpair : powerPair p V (fun m => X.pairUnit i m) =
      C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1) := by
    change (∑ m, powerGradient p (V m) * X.pairUnit i m) = _
    rw [pair_support_cyclic_sum (fun m => powerGradient p (V m) * X.pairUnit i m) i]
    simp only [V, ite_true, if_neg hin, if_neg hip]
    rw [column_gradient_nonneg_eq hp1 hC0.le, column_gradient_nonneg_eq hp1 hrc.le]
    dsimp only [b, v0, v1]
    ring
  have hdefect : normSupportDefect p (stationarityPair X.inputs i)
      (stationarityPair (cyclicReference p tau) i) =
      P * (1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1))) := by
    have h := normSupportDefect_eq_normalized hp2 (stationarityPair X.inputs i)
      (stationarityPair (cyclicReference p tau) i) (X.pair_pos i) hRefPair
    rw [heV] at h
    change normSupportDefect p (stationarityPair X.inputs i)
      (stationarityPair (cyclicReference p tau) i) = P * (1 - powerPair p V (fun m => X.pairUnit i m)) at h
    rwa [hpair] at h
  have hPC (m : Fin 3) : P * X.pairUnit i m = stationarityPair X.inputs i m := by
    dsimp only [P, SharpTriple.pairUnit]
    rw [mul_div_cancel₀ _ (X.pair_pos i).ne']
  have hZ (m : Fin 3) : projectionPairError X.inputs r i m =
      P * (X.pairUnit i m - r * b) := by
    have he : projectionPairError X.inputs r i m =
        stationarityPair X.inputs i m - r * stationarityPair X.inputs i i := by
      dsimp only [projectionPairError, projectionTotal, stationarityPair, stationarityTotal]
      simp only [Finset.sum_apply, Pi.sub_apply]
    rw [he, ← hPC m, ← hPC i]
    dsimp only [b]
    ring
  have hk1' : k < (49 / 250 : ℝ) := by linarith only [hk1]
  have hkS' : k * S < (143 / 500 : ℝ) := by linarith only [hkS]
  refine ⟨k, hk0, hk1', hkS', ?_⟩
  apply (div_le_iff₀ (curvature_scale_bounds hp).1).mpr
  rw [hdefect, hZ (projectionNext i), hZ (projectionPrev i)]
  change _ ≤ (k * ((P * (v0 - r * b)) ^ 2 + (P * (v1 - r * b)) ^ 2)) * F
  nlinarith only [hpay]

end HlawkaSchatten.AboveExponent.UpperRay
