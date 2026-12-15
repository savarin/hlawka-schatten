module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnActualBasics
public import HlawkaSchatten.AboveExponent.UpperRay.CurvatureUnitGeometry
public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairActual

/-! Original short-pair table from literal actual member/pair/total identities on the SAME quartet. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

private theorem pair_input_cyclic_sum (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ m, f m) = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem pair_gradient_lower {p B : ℝ} (hp : 1 < p) (hB : -(11 / 25 : ℝ) ≤ B) :
    -(11 / 25 : ℝ) ^ (p - 1) ≤ powerGradient p B := by
  have h : powerGradient p (-(11 / 25 : ℝ)) ≤ powerGradient p B := by
    rw [powerGradient_eq_signedPower, powerGradient_eq_signedPower]
    exact (strictMono_signedPower (by linarith only [hp] : 0 < p - 1)).monotone hB
  rwa [powerGradient_neg, column_gradient_nonneg_eq hp (by norm_num : (0 : ℝ) ≤ 11 / 25)] at h

theorem pair_actual_short_geometry {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (X : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal X.inputs m)
    (hdiag : ∀ m, X.inputUnit m m ≤ 0)
    (hu : ∀ i m, i ≠ m → 0 ≤ X.inputUnit i m)
    (htheta : ∀ m, -X.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal X.inputs m)
    (hH : ∀ i m, i ≠ m → (2 - sharpReciprocal p) * (X.inputUnit i m) ^ (p - 1) ≤ 1)
    (hg : ∀ i m, i ≠ m → -(11 / 25 : ℝ) ≤ X.pairUnit i m)
    (hhead : ∀ m, 0 ≤ X.pairUnit m m)
    (i : Fin 3) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hP : lpNorm p (stationarityPair X.inputs i) = shortPairTableP j t) :
    shortPairHeadFloor (shortPairTableR j t) ≤ X.pairUnit i i ∧
      |X.pairUnit i (projectionNext i)| ≤ shortPairTableR j t ∧
      |X.pairUnit i (projectionPrev i)| ≤ shortPairTableR j t := by
  have hp1 : 1 < p := by linarith only [hp]
  have hs0 : 0 < p - 1 := by linarith only [hp]
  have hin : i ≠ projectionNext i := by fin_cases i <;> decide
  have hip : i ≠ projectionPrev i := by fin_cases i <;> decide
  have hni := actual_upper_ray_pair_lower8 hp X i
  have hz := (upperRayZeta_bounds hp).1
  have hn : ((7 / 5 - shortPairTableP j t) / (87 / 100) : ℝ) ≤ lpNorm p (X.inputs i) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 87 / 100)).mpr
    linarith only [hni, hz, hP]
  have hb : X.pairUnit i i ∈ Icc (0 : ℝ) 1 :=
    ⟨hhead i, (le_abs_self _).trans (separation_pair_unit_abs_le_one hp X i i)⟩
  have hbal := separation_input_pair_identity X i i
  have hPhead := mul_le_mul_of_nonneg_left hb.2 (X.pair_pos i).le
  have hgeometry : stationarityTotal X.inputs i ≤ shortPairTableP j t -
      lpNorm p (X.inputs i) * (-X.inputUnit i i) := by
    nlinarith only [hbal, hPhead, hP]
  have hA : (1361 / 1000 : ℝ) + (58 / 100 : ℝ) * (1 - (17 / 4 : ℝ) / p) ≤
      2 - sharpReciprocal p := by
    have h := (sharp_upper_ray_envelope hp).2
    linarith only [h]
  have hpar := sharp_upper_ray_reciprocal hp
  have hAcap : (1361 / 1000 : ℝ) ≤ 2 - sharpReciprocal p := hpar.2.2.2.le
  have hLambda : sharpReciprocal p ≤ (639 / 1000 : ℝ) := hpar.2.1.trans hpar.2.2.1.le
  have hstat := X.stationarity (upper_ray_above_critical hp) i i
  change (2 - sharpReciprocal p) * powerGradient p (X.inputUnit i i) =
    powerGradient p (X.pairUnit (projectionNext i) i) +
      powerGradient p (X.pairUnit (projectionPrev i) i) -
        sharpReciprocal p * powerGradient p (stationarityTotal X.inputs i) at hstat
  have hdiagGrad : powerGradient p (X.inputUnit i i) = -(-X.inputUnit i i) ^ (p - 1) := by
    have h := powerGradient_neg p (-X.inputUnit i i)
    simp only [neg_neg] at h
    rwa [column_gradient_nonneg_eq hp1 (neg_nonneg.mpr (hdiag i))] at h
  rw [hdiagGrad, column_gradient_nonneg_eq hp1 (hw i).le] at hstat
  have hGN := pair_gradient_lower hp1 (hg (projectionNext i) i (Ne.symm hin))
  have hGP := pair_gradient_lower hp1 (hg (projectionPrev i) i (Ne.symm hip))
  have hDP := Real.rpow_nonneg (neg_nonneg.mpr (hdiag i)) (p - 1)
  have hAScale := mul_le_mul_of_nonneg_right hAcap hDP
  have hLambdaScale := mul_le_mul_of_nonneg_right hLambda (Real.rpow_nonneg (hw i).le (p - 1))
  have hstationary : (1361 / 1000 : ℝ) * (-X.inputUnit i i) ^ (p - 1) ≤
      (639 / 1000 : ℝ) * (stationarityTotal X.inputs i) ^ (p - 1) +
        2 * (11 / 25 : ℝ) ^ (p - 1) := by
    nlinarith only [hstat, hGN, hGP, hAScale, hLambdaScale]
  have hmember := curvature_normalized_power_sum (by linarith only [hp] : 0 < p)
    (X.inputs i) (X.input_pos i)
  change powerSum p (fun m => X.inputUnit i m) = 1 at hmember
  unfold powerSum at hmember
  rw [pair_input_cyclic_sum (fun m => |X.inputUnit i m| ^ p) i,
    abs_of_nonpos (hdiag i), abs_of_nonneg (hu i (projectionNext i) hin),
    abs_of_nonneg (hu i (projectionPrev i) hip)] at hmember
  have hmember' : (X.inputUnit i (projectionNext i)) ^ p +
      (X.inputUnit i (projectionPrev i)) ^ p + (-X.inputUnit i i) ^ p = 1 := by
    linarith only [hmember]
  have hwb (m : Fin 3) : stationarityTotal X.inputs m ∈ Icc (0 : ℝ) 1 :=
    ⟨(hw m).le, (le_abs_self _).trans (separation_total_abs_le_one hp X m)⟩
  have htMass := column_actual_total_mass hp X (fun m => (hw m).le) i
  have hmass : (stationarityTotal X.inputs (projectionNext i)) ^ p +
      (stationarityTotal X.inputs (projectionPrev i)) ^ p ≤ 1 := by
    have h0 := Real.rpow_nonneg (hw i).le p
    linarith only [htMass, h0]
  have hp0 := separation_input_pair_identity X i (projectionNext i)
  have hp1' := separation_input_pair_identity X i (projectionPrev i)
  have hpair := column_actual_pair_mass hp X i (hhead i)
  rw [hP] at hp0 hp1'
  obtain ⟨_hd, _hU0, _hU1, _hv0, _hv1, hHead, hAbs0, hAbs1⟩ :=
    short_pair_actual_table_geometry j ht hp hA hn (neg_nonneg.mpr (hdiag i)) (hw i).le
      hgeometry (htheta i) hstationary (hu i (projectionNext i) hin) (hu i (projectionPrev i) hip)
      (hH i (projectionNext i) hin) (hH i (projectionPrev i) hip) hmember'
      (hwb _) (hwb _) hmass (by linarith only [hp0]) (by linarith only [hp1']) hb
      (hg i (projectionNext i) hin) (hg i (projectionPrev i) hip) hpair
  exact ⟨hHead, hAbs0, hAbs1⟩

end HlawkaSchatten.AboveExponent.UpperRay
