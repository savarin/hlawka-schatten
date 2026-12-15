module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnLogFactorV2

/-! The original whole-ray bound p * .765^(p-1) < 1.88, with exact endpoint fences. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem column_rho765_log_upper : Real.log (153 / 200 : ℝ) ≤ -(1 / 4 : ℝ) := by
  have hroot : (153 / 200 : ℝ) ^ (1 / 2 : ℝ) ≤ (7 / 8 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 153) (b := 200) (c := 7) (d := 8) (m := 1) (n := 2)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  have h := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 153 / 200) (1 / 2 : ℝ))
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 153 / 200)] at h
  linarith only [h, hroot]

noncomputable def columnRhoPowerDecay (p : ℝ) : ℝ := p * (153 / 200 : ℝ) ^ (p - 1)

theorem column_rho_power_decay_hasDerivAt_neg {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    ∃ r : ℝ, HasDerivAt columnRhoPowerDecay r p ∧ r < 0 := by
  have hp0 : 0 < p := by linarith only [hp]
  let u := (153 / 200 : ℝ)
  have hu : 0 < u := by norm_num [u]
  have hd := (hasDerivAt_id p).mul
    (HasDerivAt.const_rpow hu ((hasDerivAt_id p).sub_const 1))
  have he : HasDerivAt columnRhoPowerDecay
      (u ^ (p - 1) * (1 + p * Real.log u)) p := by
    convert! hd using 1 <;> simp only [columnRhoPowerDecay, id_eq, one_mul, sub_zero] <;> ring
  have hl : Real.log u ≤ -(1 / 4 : ℝ) := column_rho765_log_upper
  have hm := mul_le_mul_of_nonneg_left hl hp0.le
  have hn : 1 + p * Real.log u < 0 := by linarith only [hm, hp]
  exact ⟨_, he, mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hu _) hn⟩

theorem column_rho_power_decay_antitone : AntitoneOn columnRhoPowerDecay (Ici (17 / 4 : ℝ)) := by
  apply (strictAntiOn_of_deriv_neg (convex_Ici (17 / 4 : ℝ)) ?_ ?_).antitoneOn
  · intro p hp
    obtain ⟨r, hd, _⟩ := column_rho_power_decay_hasDerivAt_neg hp
    exact hd.continuousAt.continuousWithinAt
  · intro p hp
    obtain ⟨r, hd, _⟩ := column_rho_power_decay_hasDerivAt_neg (interior_subset hp)
    rwa [hd.deriv]

theorem column_rho_power_decay_upper {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    p * (153 / 200 : ℝ) ^ (p - 1) < (47 / 25 : ℝ) := by
  have h := column_rho_power_decay_antitone (show (17 / 4 : ℝ) ∈ Ici (17 / 4 : ℝ) from le_rfl)
    hp hp
  have he : (153 / 200 : ℝ) ^ (13 / 4 : ℝ) ≤ (11 / 25 : ℝ) := by
    have h := (Checks.RationalPower.natRat_rpow_le_iff
      (a := 153) (b := 200) (c := 11) (d := 25) (m := 13) (n := 4)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h ⊢ <;> exact h
  norm_num only [columnRhoPowerDecay, show (17 / 4 : ℝ) - 1 = 13 / 4 by norm_num] at h
  linarith only [h, he]

theorem column_rho_power_below_lambda {p ell : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hpl : (47 / 25 : ℝ) ≤ p * ell) : (153 / 200 : ℝ) ^ (p - 1) < ell := by
  have h := column_rho_power_decay_upper hp
  have hp0 : 0 < p := by linarith only [hp]
  apply (mul_lt_mul_iff_left₀ hp0).mp
  nlinarith only [h, hpl]

end HlawkaSchatten.AboveExponent.UpperRay
