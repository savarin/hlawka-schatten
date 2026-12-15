module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnFixed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Original whole-ray column loss factor: actual formula and actual derivative, including Y=0. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def columnDecay (rho p : ℝ) : ℝ := Real.exp ((p - 17 / 4) * Real.log rho)
noncomputable def columnLogFactor (rho Y p : ℝ) : ℝ :=
  Real.log (p - 1) - Real.log p + (p - 17 / 4) * Real.log rho -
    (1 / p) * Real.log (1 - Y * columnDecay rho p)

theorem column_decay_base_bounds {rho Y p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ (153 / 200 : ℝ)) (hY : Y ∈ Icc (0 : ℝ) (2 / 5 : ℝ)) :
    0 < columnDecay rho p ∧ columnDecay rho p ≤ 1 ∧
      (3 / 5 : ℝ) ≤ 1 - Y * columnDecay rho p ∧ 1 - Y * columnDecay rho p ≤ 1 := by
  have hlog : Real.log rho ≤ -(47 / 200 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hrho
    linarith only [h, hrho1]
  have hr : 0 < columnDecay rho p := Real.exp_pos _
  have hr1 : columnDecay rho p ≤ 1 := by
    have h := Real.exp_le_exp.mpr
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p - 17 / 4 by linarith only [hp])
        (show Real.log rho ≤ 0 by linarith only [hlog]))
    simpa only [columnDecay, Real.exp_zero] using h
  have hprod := mul_le_mul_of_nonneg_left hr1 hY.1
  have hnonneg := mul_nonneg hY.1 hr.le
  exact ⟨hr, hr1, by linarith only [hprod, hY.2], by linarith only [hnonneg]⟩

theorem columnDecay_hasDerivAt (rho p : ℝ) :
    HasDerivAt (columnDecay rho) (columnDecay rho p * Real.log rho) p := by
  have h := ((((hasDerivAt_id p).sub_const (17 / 4 : ℝ)).mul_const (Real.log rho))).exp
  convert! h using 1 <;> simp only [columnDecay, id_eq, one_mul] <;> ring

theorem columnLogFactor_hasDerivAt_neg {rho Y p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hrho : 0 < rho) (hrho1 : rho ≤ (153 / 200 : ℝ)) (hY : Y ∈ Icc (0 : ℝ) (2 / 5 : ℝ)) :
    ∃ r : ℝ, HasDerivAt (columnLogFactor rho Y) r p ∧ r < 0 := by
  have hp0 : 0 < p := by linarith only [hp]
  have hs0 : 0 < p - 1 := by linarith only [hp]
  have hbounds := column_decay_base_bounds hp hrho hrho1 hY
  let R := columnDecay rho p
  let B := 1 - Y * R
  have hB : 0 < B := by dsimp only [B, R]; linarith only [hbounds.2.2.1]
  have hB1 : B ≤ 1 := hbounds.2.2.2
  have he := columnDecay_hasDerivAt rho p
  have hb := (hasDerivAt_const p (1 : ℝ)).sub (he.const_mul Y)
  have hbl := hb.log hB.ne'
  have hlp := (hasDerivAt_id p).log hp0.ne'
  have hls := ((hasDerivAt_id p).sub_const 1).log hs0.ne'
  have hi := (hasDerivAt_const p (1 : ℝ)).div (hasDerivAt_id p) hp0.ne'
  have hd := ((hasDerivAt_id p).sub_const (17 / 4 : ℝ)).mul_const (Real.log rho)
  have hraw := ((hls.sub hlp).add hd).sub (hi.mul hbl)
  have hderiv : HasDerivAt (columnLogFactor rho Y)
      (1 / (p * (p - 1)) + Real.log rho + Real.log B / p ^ 2 +
        Y * R * Real.log rho / (p * B)) p := by
    convert! hraw using 1 <;>
      (try simp only [columnLogFactor, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
        Function.comp_def, id_eq, one_mul, zero_mul, mul_zero, zero_sub, sub_zero])
    dsimp only [R, B]
    have hBne : 1 - Y * columnDecay rho p ≠ 0 := hB.ne'
    field_simp [hp0.ne', hs0.ne', hBne] <;> ring
  refine ⟨_, hderiv, ?_⟩
  have hlog : Real.log rho ≤ -(47 / 200 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hrho
    linarith only [h, hrho1]
  have hlogB : Real.log B ≤ 0 := Real.log_nonpos hB.le hB1
  have hrat : 1 / (p * (p - 1)) ≤ (73 / 1000 : ℝ) := by
    apply (div_le_iff₀ (mul_pos hp0 hs0)).mpr
    nlinarith only [hp, sq_nonneg (p - 17 / 4)]
  have hterm2 : Real.log B / p ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hlogB (sq_nonneg p)
  have hterm3 : Y * R * Real.log rho / (p * B) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hY.1 hbounds.1.le)
        (show Real.log rho ≤ 0 by linarith only [hlog])) (mul_nonneg hp0.le hB.le)
  linarith only [hrat, hlog, hterm2, hterm3]

theorem columnLogFactor_antitone {rho Y : ℝ} (hrho : 0 < rho)
    (hrho1 : rho ≤ (153 / 200 : ℝ)) (hY : Y ∈ Icc (0 : ℝ) (2 / 5 : ℝ)) :
    AntitoneOn (columnLogFactor rho Y) (Ici (17 / 4 : ℝ)) := by
  apply (strictAntiOn_of_deriv_neg (convex_Ici (17 / 4 : ℝ)) ?_ ?_).antitoneOn
  · intro p hp
    obtain ⟨r, hd, _⟩ := columnLogFactor_hasDerivAt_neg hp hrho hrho1 hY
    exact hd.continuousAt.continuousWithinAt
  · intro p hp
    obtain ⟨r, hd, hr⟩ := columnLogFactor_hasDerivAt_neg (interior_subset hp) hrho hrho1 hY
    rwa [hd.deriv]

end HlawkaSchatten.AboveExponent.UpperRay
