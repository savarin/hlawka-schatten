module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnSignBudget
public import Mathlib.Analysis.Convex.Mul

/-! Original final-sign ratio and its whole closed zeta interval, with no exponent subdivision. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

/-- Exactly (1-.75*.21)/(1.40-.87*.21+.15*zeta). -/
noncomputable def columnSignRatio (zeta : ℝ) : ℝ :=
  (337 / 400 : ℝ) / ((12173 / 10000 : ℝ) + (3 / 20 : ℝ) * zeta)

theorem column_sign_ratio_bounds {zeta : ℝ} (hz : 0 ≤ zeta) :
    0 < columnSignRatio zeta ∧ columnSignRatio zeta ≤ (7 / 10 : ℝ) := by
  have hd : 0 < (12173 / 10000 : ℝ) + (3 / 20 : ℝ) * zeta := by
    linarith only [hz]
  refine ⟨div_pos (by norm_num) hd, ?_⟩
  apply (div_le_iff₀ hd).mpr
  nlinarith only [hz]

theorem positive_reciprocal_chord {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y)⁻¹ ≤ a * x⁻¹ + b * y⁻¹ := by
  have h := (convexOn_zpow (𝕜 := ℝ) (-1 : ℤ)).2 hx hy ha hb hab
  simpa only [smul_eq_mul, zpow_neg_one] using h

theorem original_column_sign_ratio_endpoints :
    (17 / 2 : ℝ) * columnSignRatio 0 ^ (13 / 4 : ℝ) ≤
        (17 / 4 : ℝ) * (639 / 1000 : ℝ) - (1 / 1000 : ℝ) ∧
      (17 / 2 : ℝ) * columnSignRatio (3343 / 4000 : ℝ) ^ (13 / 4 : ℝ) ≤
        (47 / 25 : ℝ) - (1 / 1000 : ℝ) := by
  have h0 : (8425 / 12173 : ℝ) ^ (13 / 4 : ℝ) ≤ (31 / 100 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 8425) (b := 12173) (c := 31) (d := 100) (m := 13) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  have h1 : (67400 / 107413 : ℝ) ^ (13 / 4 : ℝ) ≤ (221 / 1000 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 67400) (b := 107413) (c := 221) (d := 1000) (m := 13) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  have he0 : columnSignRatio 0 = (8425 / 12173 : ℝ) := by norm_num [columnSignRatio]
  have he1 : columnSignRatio (3343 / 4000 : ℝ) = (67400 / 107413 : ℝ) := by
    norm_num [columnSignRatio]
  rw [he0, he1]
  constructor <;> linarith only [h0, h1]

theorem column_sign_ratio_base_budget {zeta : ℝ}
    (hz : zeta ∈ Icc (0 : ℝ) (3343 / 4000 : ℝ)) :
    (17 / 2 : ℝ) * columnSignRatio zeta ^ (13 / 4 : ℝ) <
      (17 / 4 : ℝ) * (639 / 1000 : ℝ) - zeta := by
  let a := ((3343 / 4000 : ℝ) - zeta) / (3343 / 4000 : ℝ)
  let b := zeta / (3343 / 4000 : ℝ)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hz.2) (by norm_num)
  have hb : 0 ≤ b := div_nonneg hz.1 (by norm_num)
  have hab : a + b = 1 := by dsimp only [a, b]; ring
  have hd : a * (12173 / 10000 : ℝ) + b * (107413 / 80000 : ℝ) =
      (12173 / 10000 : ℝ) + (3 / 20 : ℝ) * zeta := by dsimp only [a, b]; ring
  have hi := positive_reciprocal_chord
    (by norm_num : (0 : ℝ) < 12173 / 10000)
    (by norm_num : (0 : ℝ) < 107413 / 80000) ha hb hab
  rw [hd] at hi
  have hmix : columnSignRatio zeta ≤
      a * columnSignRatio 0 + b * columnSignRatio (3343 / 4000 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 337 / 400)
    convert! hm using 1 <;> norm_num [columnSignRatio, div_eq_mul_inv] <;> ring
  have hr0 := column_sign_ratio_bounds (by norm_num : (0 : ℝ) ≤ 0)
  have hr1 := column_sign_ratio_bounds (by norm_num : (0 : ℝ) ≤ 3343 / 4000)
  have hrz := column_sign_ratio_bounds hz.1
  have hpow := Real.rpow_le_rpow hrz.1.le hmix (by norm_num : (0 : ℝ) ≤ 13 / 4)
  have hc := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 13 / 4)).2
    hr0.1.le hr1.1.le ha hb hab
  simp only [smul_eq_mul] at hc
  have hscale := mul_le_mul_of_nonneg_left (hpow.trans hc)
    (by norm_num : (0 : ℝ) ≤ 17 / 2)
  have he0 := mul_le_mul_of_nonneg_left original_column_sign_ratio_endpoints.1 ha
  have he1 := mul_le_mul_of_nonneg_left original_column_sign_ratio_endpoints.2 hb
  have he : a * ((17 / 4 : ℝ) * (639 / 1000 : ℝ) - (1 / 1000 : ℝ)) +
      b * ((47 / 25 : ℝ) - (1 / 1000 : ℝ)) =
        (17 / 4 : ℝ) * (639 / 1000 : ℝ) - zeta - (1 / 1000 : ℝ) := by
    dsimp only [a, b]
    ring
  nlinarith only [hscale, he0, he1, he]

theorem column_ratio_power_decay_antitone {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ (7 / 10 : ℝ)) :
    AntitoneOn (fun p : ℝ => p * R ^ (p - 1)) (Ici (17 / 4 : ℝ)) := by
  have hd (p : ℝ) (hp : (17 / 4 : ℝ) ≤ p) :
      ∃ r : ℝ, HasDerivAt (fun p : ℝ => p * R ^ (p - 1)) r p ∧ r < 0 := by
    have hp0 : 0 < p := by linarith only [hp]
    have hraw := (hasDerivAt_id p).mul
      (HasDerivAt.const_rpow hR ((hasDerivAt_id p).sub_const 1))
    have he : HasDerivAt (fun p : ℝ => p * R ^ (p - 1))
        (R ^ (p - 1) * (1 + p * Real.log R)) p := by
      convert! hraw using 1 <;> simp only [id_eq, one_mul] <;> ring
    have hl : Real.log R ≤ -(3 / 10 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos hR
      linarith only [h, hR1]
    have hm := mul_le_mul_of_nonneg_left hl hp0.le
    have hn : 1 + p * Real.log R < 0 := by linarith only [hm, hp]
    exact ⟨_, he, mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hR _) hn⟩
  apply (strictAntiOn_of_deriv_neg (convex_Ici (17 / 4 : ℝ)) ?_ ?_).antitoneOn
  · intro p hp
    obtain ⟨r, hr, _⟩ := hd p hp
    exact hr.continuousAt.continuousWithinAt
  · intro p hp
    obtain ⟨r, hr, _⟩ := hd p (interior_subset hp)
    rwa [hr.deriv]

theorem column_sign_ratio_allp_budget {p zeta : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hz : zeta ∈ Icc (0 : ℝ) (3343 / 4000 : ℝ)) :
    2 * p * columnSignRatio zeta ^ (p - 1) <
      (17 / 4 : ℝ) * (639 / 1000 : ℝ) - zeta := by
  have hR := column_sign_ratio_bounds hz.1
  have hm := column_ratio_power_decay_antitone hR.1 hR.2
    (show (17 / 4 : ℝ) ∈ Ici (17 / 4 : ℝ) from le_rfl) hp hp
  norm_num only [show (17 / 4 : ℝ) - 1 = 13 / 4 by norm_num] at hm
  have h := column_sign_ratio_base_budget hz
  nlinarith only [hm, h]

theorem column_final_sign_positive {p ell zeta w e0 e1 t : ℝ}
    (hp : (17 / 4 : ℝ) ≤ p) (hz : zeta ∈ Icc (0 : ℝ) (3343 / 4000 : ℝ))
    (hpl : (17 / 4 : ℝ) * (639 / 1000 : ℝ) - zeta ≤ p * ell) (hw : 0 < w)
    (he0 : e0 ≤ columnSignRatio zeta ^ (p - 1) * w ^ (p - 1))
    (he1 : e1 ≤ columnSignRatio zeta ^ (p - 1) * w ^ (p - 1))
    (hactual : t = ell * w ^ (p - 1) - e0 - e1) : 0 < t := by
  have hb := column_sign_ratio_allp_budget hp hz
  have hp0 : 0 < p := by linarith only [hp]
  have hcost : 2 * columnSignRatio zeta ^ (p - 1) < ell := by
    apply (mul_lt_mul_iff_left₀ hp0).mp
    nlinarith only [hb, hpl]
  have hm := mul_lt_mul_of_pos_right hcost (Real.rpow_pos_of_pos hw (p - 1))
  nlinarith only [he0, he1, hactual, hm]

end HlawkaSchatten.AboveExponent.UpperRay
