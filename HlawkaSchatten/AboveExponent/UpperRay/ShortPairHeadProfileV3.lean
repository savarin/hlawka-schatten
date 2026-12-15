module

public import HlawkaSchatten.AboveExponent.UpperRay.PairFixedBudgetsV2
public import HlawkaSchatten.AboveExponent.UpperRay.NegativePowerConvex
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Original Q7 short-pair head-floor inverse factors on the entire required closed R range. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def shortPairHeadBase (R : ℝ) : ℝ := 1 - R ^ (17 / 4 : ℝ) - (11 / 25 : ℝ) ^ (17 / 4 : ℝ)

theorem shortPairHeadBase_pos {R : ℝ} (hR : R ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) :
    0 < shortPairHeadBase R := by
  have hR0 : 0 ≤ R := by linarith only [hR.1]
  have hR1 : R ≤ 1 := by linarith only [hR.2]
  have hRp := Real.rpow_le_rpow_of_exponent_ge' hR0 hR1
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 17 / 4)
  have hmax := pow_le_pow_left₀ hR0 hR.2 4
  have hgp := Real.rpow_le_rpow_of_exponent_ge' (by norm_num : (0 : ℝ) ≤ 11 / 25)
    (by norm_num : (11 / 25 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 17 / 4)
  norm_num at hRp hmax hgp
  unfold shortPairHeadBase
  nlinarith only [hRp, hmax, hgp]

theorem shortPairHeadBase_concave :
    ConcaveOn ℝ (Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) shortPairHeadBase := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := (convexOn_rpow (p := (17 / 4 : ℝ)) (by norm_num)).2
    (show (0 : ℝ) ≤ x by linarith only [hx.1])
    (show (0 : ℝ) ≤ y by linarith only [hy.1]) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have he := congrArg (fun z : ℝ => z * (1 - (11 / 25 : ℝ) ^ (17 / 4 : ℝ))) hab
  unfold shortPairHeadBase
  nlinarith only [hc, he]

theorem shortPairHeadBase_antitone :
    AntitoneOn shortPairHeadBase (Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) := by
  intro x hx y hy hxy
  have h := Real.rpow_le_rpow (by linarith only [hx.1] : 0 ≤ x) hxy (by norm_num : (0 : ℝ) ≤ 17 / 4)
  unfold shortPairHeadBase
  linarith only [h]

theorem shortPairHeadInverse_convex {r : ℝ} (hr : r ≤ 0) :
    ConvexOn ℝ (Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) (fun R => shortPairHeadBase R ^ r) :=
  convex_negative_power_of_concave shortPairHeadBase_concave (fun _ hR => shortPairHeadBase_pos hR) hr

theorem shortPairHeadInverse_monotone {r : ℝ} (hr : r ≤ 0) :
    MonotoneOn (fun R => shortPairHeadBase R ^ r) (Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) :=
  negative_power_monotone_of_antitone shortPairHeadBase_antitone (fun _ hR => shortPairHeadBase_pos hR) hr

theorem shortPairHeadFloor_antitone :
    AntitoneOn shortPairHeadFloor (Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) := by
  intro x hx y hy hxy
  exact Real.rpow_le_rpow (shortPairHeadBase_pos hy).le (shortPairHeadBase_antitone hx hy hxy) (by norm_num)

theorem short_pair_head_floor_global {R : ℝ} (hR : R ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) :
    (116 / 125 : ℝ) < shortPairHeadFloor R := by
  have hm := shortPairHeadFloor_antitone hR (by norm_num : (693 / 1000 : ℝ) ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ)) hR.2
  exact original_short_pair_endpoint_6.1.trans_le hm

end HlawkaSchatten.AboveExponent.UpperRay
