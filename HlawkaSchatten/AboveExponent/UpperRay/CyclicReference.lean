module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicMaximumInteriorV2
public import HlawkaSchatten.AboveExponent.Cyclic.ReferenceData
public import HlawkaSchatten.AboveExponent.Checks.Powers

/-! The actual upper-ray cyclic reference and the two original tangent identities. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

theorem cyclic_a_upper_ray_lower {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (193 / 250 : ℝ) < (3 : ℝ) ^ (-(1 / p)) := by
  have h := (Checks.RationalPower.le_natRat_rpow_iff
    (a := 1) (b := 3) (c := 7721) (d := 10000) (m := 4) (n := 17)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h
  have ha0 : (7721 / 10000 : ℝ) ≤ (3 : ℝ) ^ (-(4 / 17 : ℝ)) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    norm_num
    exact h
  have hp0 : 0 < p := by linarith
  have hi : 1 / p ≤ (4 / 17 : ℝ) := (div_le_iff₀ hp0).mpr (by linarith)
  have hm := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (neg_le_neg hi)
  exact (by norm_num : (193 / 250 : ℝ) < 7721 / 10000).trans_le (ha0.trans hm)

theorem cyclic_upper_ray_reference_bounds {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p) :
    let u := 1 / cyclicA p tau
    let d := tau * u
    let r := (1 - tau) / 2
    let C := 2 / cyclicB p tau
    0 < u ∧ 0 < d ∧ 0 < r ∧ r < (3 / 20 : ℝ) ∧ 0 < C ∧ C ≤ 1 := by
  have hi := cyclic_maximizer_interval hp ht hmax
  have ht0 : 0 < tau := by linarith [hi.1]
  have hB := cyclicB_ge_two (by linarith : 0 < p) tau
  have hBpos : 0 < cyclicB p tau := by linarith
  have hu : 0 < 1 / cyclicA p tau := one_div_pos.mpr (cyclicA_pos ht0.le)
  refine ⟨hu, mul_pos ht0 hu, by linarith [hi.2], by linarith [hi.1],
    div_pos (by norm_num) hBpos, ?_⟩
  exact (div_le_one hBpos).mpr hB

theorem cyclic_upper_ray_tangent_powers {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p) :
    let a := 1 / (3 : ℝ) ^ (1 / p)
    let u := 1 / cyclicA p tau
    let d := tau * u
    let r := (1 - tau) / 2
    let C := 2 / cyclicB p tau
    ((2 - 1 / cyclicConstant p) * d ^ (p - 1) =
      (1 / cyclicConstant p) * a ^ (p - 1) - 2 * (r * C) ^ (p - 1)) ∧
    ((2 - 1 / cyclicConstant p) * u ^ (p - 1) =
      C ^ (p - 1) - (1 / cyclicConstant p) * a ^ (p - 1) + (r * C) ^ (p - 1)) := by
  have hp2 : 2 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hi := cyclic_maximizer_interval hp ht hmax
  have hs := cyclic_maximizer_stationary hp ht hmax
  let a := 1 / (3 : ℝ) ^ (1 / p)
  let u := 1 / cyclicA p tau
  let d := tau * u
  let r := (1 - tau) / 2
  let C := 2 / cyclicB p tau
  have hpos := cyclic_upper_ray_reference_bounds hp ht hmax
  change 0 < u ∧ 0 < d ∧ 0 < r ∧ r < (3 / 20 : ℝ) ∧ 0 < C ∧ C ≤ 1 at hpos
  have ha : 0 < a := by dsimp only [a]; positivity
  have hrc : 0 < r * C := mul_pos hpos.2.2.1 hpos.2.2.2.2.1
  have hj := cyclic_tangent_identities_of_jet hp2 (1 / cyclicConstant p)
    ⟨by linarith [hi.1], hi.2⟩ hs.1 hs.2
  change ((2 - 1 / cyclicConstant p) * powerGradient p (-d) +
    (1 / cyclicConstant p) * powerGradient p a = 2 * powerGradient p (r * C)) ∧
    ((2 - 1 / cyclicConstant p) * powerGradient p u +
      (1 / cyclicConstant p) * powerGradient p a = powerGradient p C + powerGradient p (r * C)) at hj
  simp only [powerGradient_neg, powerGradient_nonnegative_eq hp1 hpos.2.1.le,
    powerGradient_nonnegative_eq hp1 ha.le, powerGradient_nonnegative_eq hp1 hrc.le,
    powerGradient_nonnegative_eq hp1 hpos.1.le, powerGradient_nonnegative_eq hp1 hpos.2.2.2.2.1.le] at hj
  change ((2 - 1 / cyclicConstant p) * d ^ (p - 1) =
    (1 / cyclicConstant p) * a ^ (p - 1) - 2 * (r * C) ^ (p - 1)) ∧
    ((2 - 1 / cyclicConstant p) * u ^ (p - 1) =
      C ^ (p - 1) - (1 / cyclicConstant p) * a ^ (p - 1) + (r * C) ^ (p - 1))
  constructor <;> nlinarith only [hj.1, hj.2]

theorem cyclic_upper_ray_reference_exists {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    ∃ tau ∈ Ioo (7 / 10 : ℝ) 1, cyclicRatio p tau = cyclicConstant p ∧
      cyclicCostPerInput p (1 / cyclicConstant p) tau = 0 ∧
      cyclicCostSlope p (1 / cyclicConstant p) tau = 0 := by
  obtain ⟨tau, ht, hmax⟩ := cyclic_maximum_attained (by linarith : 1 < p)
  have hi := cyclic_maximizer_interval hp ht hmax
  have hs := cyclic_maximizer_stationary hp ht hmax
  exact ⟨tau, hi, hmax, hs⟩

theorem cyclic_upper_ray_reference_stationarity {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p) :
    ∀ i m : Fin 3,
      (2 - 1 / cyclicConstant p) * powerGradient p
          (cyclicReference p tau i m / lpNorm p (cyclicReference p tau i)) +
        (1 / cyclicConstant p) * powerGradient p
          (stationarityTotal (cyclicReference p tau) m / lpNorm p (stationarityTotal (cyclicReference p tau))) =
        powerGradient p (stationarityPair (cyclicReference p tau) (projectionNext i) m /
          lpNorm p (stationarityPair (cyclicReference p tau) (projectionNext i))) +
        powerGradient p (stationarityPair (cyclicReference p tau) (projectionPrev i) m /
          lpNorm p (stationarityPair (cyclicReference p tau) (projectionPrev i))) := by
  have hi := cyclic_maximizer_interval hp ht hmax
  have hs := cyclic_maximizer_stationary hp ht hmax
  exact cyclicReference_stationarity (by linarith : 2 < p) (1 / cyclicConstant p)
    ⟨by linarith [hi.1], hi.2⟩ hs.1 hs.2

theorem cyclic_upper_ray_reference_cost {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p) :
    pairSizeSum (lpNorm p) (cyclicReference p tau 0) (cyclicReference p tau 1) (cyclicReference p tau 2) =
      (2 - 1 / cyclicConstant p) * inputSizeSum (lpNorm p) (cyclicReference p tau 0)
        (cyclicReference p tau 1) (cyclicReference p tau 2) +
      (1 / cyclicConstant p) * lpNorm p (stationarityTotal (cyclicReference p tau)) := by
  have hi := cyclic_maximizer_interval hp ht hmax
  have hs := cyclic_maximizer_stationary hp ht hmax
  exact cyclicReference_cost_eq (by linarith : 2 < p) (1 / cyclicConstant p)
    ⟨by linarith [hi.1], hi.2⟩ hs.1

end HlawkaSchatten.AboveExponent.UpperRay
