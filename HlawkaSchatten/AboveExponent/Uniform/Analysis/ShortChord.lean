/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Analysis.ShortMoment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Direct endpoint-one curvature by integration by parts and exact short-row moments. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open Set

private theorem chord_pos {Y q : ℝ} (hY : 0 < Y) (hY1 : Y ≤ 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : 0 < Y + (1 - Y) * q :=
  add_pos_of_pos_of_nonneg hY (mul_nonneg (sub_nonneg.mpr hY1) hq.1)

private theorem centered_linear_integral (a : ℝ) :
    (∫ q in (0 : ℝ)..1, 1 + a * (q - 1 / 2)) = 1 := by
  have hI : IntervalIntegrable (fun q : ℝ => q - 1 / 2) MeasureTheory.volume 0 1 :=
    (continuous_id.sub continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const) (hI.const_mul a),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun q : ℝ => q) (g := fun _ : ℝ => (1 / 2 : ℝ))
      (continuous_id.intervalIntegrable (0 : ℝ) 1) (intervalIntegrable_const),
    integral_id]
  norm_num

/-- The convex-power lower moment is proved by an actual tangent and its zero centered integral. -/
theorem chord_power_integral_lower {b Y : ℝ}
    (hb : 1 ≤ b) (hY : 0 < Y) (hY1 : Y ≤ 1) :
    ((1 + Y) / 2) ^ b ≤ ∫ q in (0 : ℝ)..1, (Y + (1 - Y) * q) ^ b := by
  let M : ℝ := (1 + Y) / 2
  let d : ℝ := (1 - Y) / M
  have hM : 0 < M := by dsimp only [M]; linarith
  have hpow : 0 < M ^ b := Real.rpow_pos_of_pos hM b
  have ht (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
      M ^ b * (1 + (b * d) * (q - 1 / 2)) ≤ (Y + (1 - Y) * q) ^ b := by
    have hL := chord_pos hY hY1 hq
    have hX : 0 < (Y + (1 - Y) * q) / M := div_pos hL hM
    have h := one_add_mul_self_le_rpow_one_add
      (s := (Y + (1 - Y) * q) / M - 1) (by linarith) hb
    rw [show 1 + ((Y + (1 - Y) * q) / M - 1) = (Y + (1 - Y) * q) / M by ring,
      Real.div_rpow hL.le hM.le] at h
    have hm := mul_le_mul_of_nonneg_left h hpow.le
    have he : (Y + (1 - Y) * q) / M - 1 = d * (q - 1 / 2) := by
      dsimp only [d, M]
      field_simp [show 1 + Y ≠ 0 by linarith]
      <;> ring
    have hc : M ^ b * ((Y + (1 - Y) * q) ^ b / M ^ b) = (Y + (1 - Y) * q) ^ b := by
      rw [mul_comm, div_mul_cancel₀ _ hpow.ne']
    rw [he, hc] at hm
    convert hm using 1 <;> ring
  have hLI : IntervalIntegrable (fun q : ℝ => (Y + (1 - Y) * q) ^ b)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.rpow_const
      (fun q hq => Or.inl (chord_pos hY hY1 hq).ne')
  have hAI : IntervalIntegrable (fun q : ℝ => M ^ b * (1 + (b * d) * (q - 1 / 2)))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1) hAI hLI
    (fun q hq => ht q ⟨hq.1.le, hq.2.le⟩)
  rw [intervalIntegral.integral_const_mul, centered_linear_integral, mul_one] at hi
  exact hi

/-- The signed weight is split before estimating either of the two resulting moments. -/
theorem signed_chord_integral_identity {b Y : ℝ}
    (hY : 0 < Y) (hY1 : Y ≤ 1) (w : ℝ) :
    (∫ q in (0 : ℝ)..1, (1 - (1 + w) * q) * (Y + (1 - Y) * q) ^ b) =
      (1 - w) / 2 * (∫ q in (0 : ℝ)..1, (Y + (1 - Y) * q) ^ b) -
        (1 + w) * b * (1 - Y) / 2 *
          (∫ q in (0 : ℝ)..1, q * (1 - q) * (Y + (1 - Y) * q) ^ (b - 1)) := by
  let L : ℝ → ℝ := fun q => Y + (1 - Y) * q
  let P : ℝ → ℝ := fun q => L q ^ b
  let DP : ℝ → ℝ := fun q => b * (1 - Y) * L q ^ (b - 1)
  let A : ℝ → ℝ := fun q => q * (1 - q)
  let DA : ℝ → ℝ := fun q => 1 - 2 * q
  have hPC (r : ℝ) : ContinuousOn (fun q => L q ^ r) (Icc (0 : ℝ) 1) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.rpow_const
      (fun q hq => Or.inl (chord_pos hY hY1 hq).ne')
  have hdP (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : HasDerivAt P (DP q) q := by
    have h := (((hasDerivAt_id q).const_mul (1 - Y)).const_add Y).rpow_const
      (p := b) (Or.inl (chord_pos hY hY1 hq).ne')
    simp only [id_eq] at h
    dsimp only [P, DP, L]
    convert! h using 1 <;> ring
  have hdA (q : ℝ) : HasDerivAt A (DA q) q := by
    have h := (hasDerivAt_id q).mul ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q))
    convert! h using 1 <;> simp only [A, DA, Pi.sub_apply, id_eq] <;> ring
  have hDAI : IntervalIntegrable DA MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hDPI : IntervalIntegrable DP MeasureTheory.volume 0 1 :=
    ((hPC (b - 1)).const_mul (b * (1 - Y))).intervalIntegrable_of_Icc (by norm_num)
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun q _hq => hdA q)
    (fun q hq => hdP q (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hq))
    hDAI hDPI
  have heq : (∫ q in (0 : ℝ)..1, A q * DP q) =
      b * (1 - Y) * (∫ q in (0 : ℝ)..1, q * (1 - q) * L q ^ (b - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro q _hq
    dsimp only [A, DP]
    ring
  rw [heq] at hp
  have hboundary : A 1 * P 1 - A 0 * P 0 = 0 := by simp [A]
  rw [hboundary, zero_sub] at hp
  have hPI : IntervalIntegrable P MeasureTheory.volume 0 1 :=
    (hPC b).intervalIntegrable_of_Icc (by norm_num)
  have hDAPI : IntervalIntegrable (fun q => DA q * P q) MeasureTheory.volume 0 1 :=
    hDAI.mul_continuousOn (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hPC b)
  calc
    _ = ∫ q in (0 : ℝ)..1, (1 - w) / 2 * P q + (1 + w) / 2 * (DA q * P q) := by
      apply intervalIntegral.integral_congr
      intro q _hq
      dsimp only [P, L, DA]
      ring
    _ = (1 - w) / 2 * (∫ q in (0 : ℝ)..1, P q) +
        (1 + w) / 2 * (∫ q in (0 : ℝ)..1, DA q * P q) := by
      rw [intervalIntegral.integral_add (hPI.const_mul _) (hDAPI.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [show (∫ q in (0 : ℝ)..1, DA q * P q) =
        -(b * (1 - Y) * (∫ q in (0 : ℝ)..1, q * (1 - q) * L q ^ (b - 1))) by linarith only [hp]]
      dsimp only [P, L]
      ring

/-- The exact short endpoint lower coefficient for every exponent in the upper row. -/
theorem shortChord_integral_lower {p w Y : ℝ}
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17 / 4) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hY : 59 / 100 ≤ Y) (hY1 : Y ≤ 1) :
    ((1 + Y) / 2) ^ (p - 3) * (p - 1) *
      ((1 - w) * ((1 + Y) / 2) / 2 -
        (201 / 200 : ℝ) * (1 + w) * (p - 2) * (1 - Y) / 12) ≤
      (p - 1) * (∫ q in (0 : ℝ)..1,
        (1 - (1 + w) * q) * (Y + (1 - Y) * q) ^ (p - 2)) := by
  let M : ℝ := (1 + Y) / 2
  have hY0 : 0 < Y := by linarith
  have hM : 0 < M := by dsimp only [M]; linarith
  have hI := chord_power_integral_lower (show 1 ≤ p - 2 by linarith) hY0 hY1
  have hJ := shortRow_moment_upper (show 0 ≤ p - 3 by linarith)
    (show p - 3 ≤ 5 / 4 by linarith) hY hY1
  have hIpaid := mul_le_mul_of_nonneg_left hI
    (show 0 ≤ (1 - w) / 2 by linarith)
  have hwP : 0 ≤ 1 + w := by linarith only [hw0]
  have hpP : 0 ≤ p - 2 := by linarith only [hp3]
  have hYP : 0 ≤ 1 - Y := sub_nonneg.mpr hY1
  have hJpaid := mul_le_mul_of_nonneg_left hJ
    (div_nonneg (mul_nonneg (mul_nonneg hwP hpP) hYP) (by norm_num : (0 : ℝ) ≤ 12))
  have hpow : M ^ (p - 2) = M ^ (p - 3) * M := by
    rw [show p - 2 = (p - 3) + 1 by ring, Real.rpow_add hM, Real.rpow_one]
  rw [signed_chord_integral_identity hY0 hY1 w]
  have h := mul_le_mul_of_nonneg_left (sub_le_sub hIpaid hJpaid)
    (show 0 ≤ p - 1 by linarith)
  dsimp only [M] at hpow
  rw [hpow] at h
  convert h using 1 <;> ring

/-- The linear lower power used in the final polynomial payment, including `y=0` and `Y=1`. -/
theorem shortChord_power_lower {y Y : ℝ}
    (hy0 : 0 ≤ y) (hy5 : y ≤ 5 / 4) (hY : 59 / 100 ≤ Y) :
    0 < 1 - y * (1 - (1 + Y) / 2) / ((1 + Y) / 2) ∧
      1 - y * (1 - (1 + Y) / 2) / ((1 + Y) / 2) ≤ ((1 + Y) / 2) ^ y := by
  let M : ℝ := (1 + Y) / 2
  have hM : 0 < M := by dsimp only [M]; linarith
  have he := Real.add_one_le_exp (y * Real.log M)
  have hlog := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hM) hy0
  have hlow : 1 - y * (1 - M) / M ≤ M ^ y := by
    rw [Real.rpow_def_of_pos hM]
    rw [mul_comm (Real.log M) y]
    have hi : 1 - y * (1 - M) / M = 1 + y * (1 - M⁻¹) := by
      field_simp [hM.ne']
      <;> ring
    rw [hi]
    linarith only [he, hlog]
  have hpos : 0 < 1 - y * (1 - M) / M := by
    apply (sub_pos.mpr ((div_lt_one hM).mpr ?_))
    by_cases hM1 : M ≤ 1
    · have hy := mul_le_mul_of_nonneg_right hy5 (sub_nonneg.mpr hM1)
      dsimp only [M] at hy ⊢
      nlinarith only [hy, hY]
    · have hy := mul_nonpos_of_nonneg_of_nonpos hy0 (by linarith : 1 - M ≤ 0)
      linarith only [hy, hM]
  exact ⟨hpos, hlow⟩

end HlawkaSchatten.AboveExponent.Uniform
