module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairFactorsV3
public import Mathlib.Analysis.Convex.Mul

/-! Original Q7 continuous convexity of the actual short-pair coefficient, no endpoint interpolation oracle. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem short_pair_budget_convex :
    ConvexOn ℝ (Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) shortPairBudget := by
  let S : Set ℝ := Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)
  have hRatio : ConvexOn ℝ S shortPairRatio := shortPairRatio_convex.subset
    (fun R hR => (show (3 / 20 : ℝ) < R by have hR' : (11 / 25 : ℝ) ≤ R := hR.1; linarith only [hR'])) (convex_Icc _ _)
  have hRatioMono : MonotoneOn shortPairRatio S := by
    intro x hx y hy hxy
    exact shortPairRatio_monotone hx.1 hy.1 hxy
  have hRatio0 (R : ℝ) (_hR : R ∈ S) : 0 ≤ shortPairRatio R := by
    unfold shortPairRatio
    exact div_nonneg (Real.rpow_nonneg (by have h := _hR.1; linarith : 0 ≤ R) _) (sq_nonneg _)
  have hInv1 := shortPairHeadInverse_convex (r := (-(13 / 34 : ℝ))) (by norm_num)
  have hInv2 := shortPairHeadInverse_convex (r := (-(13 / 17 : ℝ))) (by norm_num)
  have hInv1Mono := shortPairHeadInverse_monotone (r := (-(13 / 34 : ℝ))) (by norm_num)
  have hInv2Mono := shortPairHeadInverse_monotone (r := (-(13 / 17 : ℝ))) (by norm_num)
  have hPow : ConvexOn ℝ S (fun R : ℝ => R ^ (13 / 4 : ℝ)) :=
    (convexOn_rpow (p := (13 / 4 : ℝ)) (by norm_num)).subset
      (fun R hR => (show (0 : ℝ) ≤ R by have h := hR.1; linarith)) (convex_Icc _ _)
  have hPowMono : MonotoneOn (fun R : ℝ => R ^ (13 / 4 : ℝ)) S := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow (by have h := hx.1; linarith) hxy (by norm_num)
  have hProd1 := hRatio.mul hInv1 (fun R hR => hRatio0 R hR)
    (fun R hR => Real.rpow_nonneg (shortPairHeadBase_pos hR).le _) (hRatioMono.monovaryOn hInv1Mono)
  have hProd2 := hPow.mul hInv2
    (fun R hR => Real.rpow_nonneg (by have h := hR.1; linarith) _)
    (fun R hR => Real.rpow_nonneg (shortPairHeadBase_pos hR).le _) (hPowMono.monovaryOn hInv2Mono)
  have hFirst : ConvexOn ℝ S (fun R => (4 / 17 : ℝ) * shortPairRatio R *
      shortPairHeadBase R ^ (-(13 / 34 : ℝ))) := by
    simpa only [smul_eq_mul, Pi.mul_apply, mul_assoc] using
      ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 4 / 17) hProd1
  have hSecond : ConvexOn ℝ S (fun R => (13 / 4 : ℝ) * (3 / 20 : ℝ) ^ (13 / 4 : ℝ) *
      R ^ (13 / 4 : ℝ) * shortPairHeadBase R ^ (-(13 / 17 : ℝ))) := by
    simpa only [smul_eq_mul, Pi.mul_apply, mul_assoc] using
      ConvexOn.smul (by positivity : (0 : ℝ) ≤ (13 / 4 : ℝ) * (3 / 20 : ℝ) ^ (13 / 4 : ℝ)) hProd2
  have hSum := hFirst.add hSecond
  refine ⟨hSum.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmid : a * x + b * y ∈ S := by simpa only [smul_eq_mul] using hSum.1 hx hy ha hb hab
  have h := hSum.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [short_pair_budget_factors hmid, short_pair_budget_factors hx, short_pair_budget_factors hy]
  exact h

theorem short_pair_budget_monotone :
    MonotoneOn shortPairBudget (Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := by linarith only [hx.1]
  have hy0 : 0 ≤ y := by linarith only [hy.1]
  have hRx := shortPairRatio_monotone hx.1 hy.1 hxy
  have hI1 := shortPairHeadInverse_monotone (r := (-(13 / 34 : ℝ))) (by norm_num) hx hy hxy
  have hI2 := shortPairHeadInverse_monotone (r := (-(13 / 17 : ℝ))) (by norm_num) hx hy hxy
  have hRpow := Real.rpow_le_rpow hx0 hxy (by norm_num : (0 : ℝ) ≤ 13 / 4)
  have hRatY : 0 ≤ shortPairRatio y := by
    unfold shortPairRatio
    exact div_nonneg (Real.rpow_nonneg hy0 _) (sq_nonneg _)
  have hP1 := mul_le_mul hRx hI1
    (Real.rpow_nonneg (shortPairHeadBase_pos hx).le _) hRatY
  have hP2 := mul_le_mul hRpow hI2
    (Real.rpow_nonneg (shortPairHeadBase_pos hx).le _) (Real.rpow_nonneg hy0 _)
  have h1 := mul_le_mul_of_nonneg_left hP1 (by norm_num : (0 : ℝ) ≤ 4 / 17)
  have h2 := mul_le_mul_of_nonneg_left hP2
    (by positivity : (0 : ℝ) ≤ (13 / 4 : ℝ) * (3 / 20 : ℝ) ^ (13 / 4 : ℝ))
  rw [short_pair_budget_factors hx, short_pair_budget_factors hy]
  nlinarith only [h1, h2]

end HlawkaSchatten.AboveExponent.UpperRay
