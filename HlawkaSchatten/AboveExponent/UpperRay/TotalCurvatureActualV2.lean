module

public import HlawkaSchatten.AboveExponent.UpperRay.CurvatureUnitGeometry
public import HlawkaSchatten.AboveExponent.UpperRay.TotalPointwise
public import HlawkaSchatten.AboveExponent.Comparison.SkewSupport

/-! Original Q7 total curvature as literal normSupportDefect and the SAME raw mean-zero total error. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

theorem total_actual_normSupport_curvature {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1) (X : SharpTriple p)
    (hfloor : ∀ m, (6 / 25 : ℝ) ≤ stationarityTotal X.inputs m) :
    let a := (3 : ℝ) ^ (-(1 / p))
    let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
    let W := projectionTotalError X.inputs a
    let gamma := (W 0 + W 1 + W 2) / 3
    (39 / 100 : ℝ) * (∑ m, (W m - gamma) ^ 2) ≤
      (1 / cyclicConstant p) * normSupportDefect p (stationarityTotal X.inputs)
        (stationarityTotal (cyclicReference p tau)) / F := by
  let a := (3 : ℝ) ^ (-(1 / p))
  let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
  let W := projectionTotalError X.inputs a
  let gamma := (W 0 + W 1 + W 2) / 3
  have hp2 : 2 < p := by linarith only [hp]
  have href := cyclicReference_norms hp2 ht
  have heTotal : stationarityTotal (cyclicReference p tau) = (fun _ : Fin 3 => a) := by
    rw [href.2.2.2.1]
    funext m
    dsimp only [a]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [one_div]
  have hdefect : normSupportDefect p (stationarityTotal X.inputs)
      (stationarityTotal (cyclicReference p tau)) =
        1 - powerPair p (fun _ : Fin 3 => a) (stationarityTotal X.inputs) := by
    have h := normSupportDefect_eq_normalized hp2 (stationarityTotal X.inputs)
      (stationarityTotal (cyclicReference p tau))
      (by rw [X.total_one]; norm_num) (by rw [href.2.2.2.2.1]; norm_num)
    rw [X.total_one, href.2.2.2.2.1] at h
    simpa only [heTotal, div_one, one_mul] using h
  have hvar : (∑ m, (W m - gamma) ^ 2) =
      (stationarityTotal X.inputs 0 - a) ^ 2 + (stationarityTotal X.inputs 1 - a) ^ 2 +
        (stationarityTotal X.inputs 2 - a) ^ 2 -
          ((stationarityTotal X.inputs 0 - a) + (stationarityTotal X.inputs 1 - a) +
            (stationarityTotal X.inputs 2 - a)) ^ 2 / 3 := by
    rw [Fin.sum_univ_three]
    dsimp only [W, gamma, projectionTotalError, projectionTotal, stationarityTotal]
    simp only [Finset.sum_apply]
    ring
  have hv := sharp_total_upper_ray_variance hp X hfloor
  have hF := curvature_scale_bounds hp
  change (39 / 100 : ℝ) * (∑ m, (W m - gamma) ^ 2) ≤
    (1 / cyclicConstant p) * normSupportDefect p (stationarityTotal X.inputs)
      (stationarityTotal (cyclicReference p tau)) / F
  apply (le_div_iff₀ hF.1).mpr
  rw [hdefect, hvar]
  change F * (39 / 100 : ℝ) * _ ≤ _ at hv
  nlinarith only [hv]

end HlawkaSchatten.AboveExponent.UpperRay
