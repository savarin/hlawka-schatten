module

public import HlawkaSchatten.AboveExponent.UpperRay.TotalCurvatureParametersV2

/-! Actual reciprocal divided by reference powers and the original positive total-row reserve. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

theorem cyclic_reciprocal_div_a_pow_lower {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (m : ℕ) :
    (317 / 500 : ℝ) / ((309 / 400 : ℝ) ^ m) * ((17 / 4 : ℝ) / p) *
      Real.exp (-((67 / 1000 : ℝ) + (m : ℝ) * (63 / 1000 : ℝ)) * (p - 17 / 4)) ≤
      (1 / cyclicConstant p) / (((3 : ℝ) ^ (-(1 / p))) ^ m) := by
  let a : ℝ := (3 : ℝ) ^ (-(1 / p))
  let h : ℝ := (17 / 4 : ℝ) / p
  let T : ℝ := (317 / 500 : ℝ) / ((309 / 400 : ℝ) ^ m) * h *
    Real.exp (-((67 / 1000 : ℝ) + (m : ℝ) * (63 / 1000 : ℝ)) * (p - 17 / 4))
  have hp0 : 0 < p := by linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have hT : 0 ≤ T := by dsimp only [T, h]; positivity
  have h0 : (309 / 400 : ℝ) ^ m ≠ 0 := by positivity
  have hpow := pow_le_pow_left₀ ha.le (cyclic_a_tight_rate_upper hp) m
  rw [mul_pow, ← Real.exp_natCast_mul] at hpow
  apply (le_div_iff₀ (pow_pos ha m)).mpr
  change T * a ^ m ≤ _
  calc
    _ ≤ T * ((309 / 400 : ℝ) ^ m *
        Real.exp ((m : ℝ) * ((63 / 1000 : ℝ) * (p - 17 / 4)))) :=
      mul_le_mul_of_nonneg_left hpow hT
    _ = (317 / 500 : ℝ) * h *
        (Real.exp (-((67 / 1000 : ℝ) + (m : ℝ) * (63 / 1000 : ℝ)) * (p - 17 / 4)) *
          Real.exp ((m : ℝ) * ((63 / 1000 : ℝ) * (p - 17 / 4)))) := by
      dsimp only [T]
      field_simp [h0] <;> ring
    _ = (317 / 500 : ℝ) * h * Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4)) := by
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := cyclic_reciprocal_lower_rate hp

theorem curvature_eta_decay {p r : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (hr : r ≤ (3 / 10 : ℝ)) :
    (147 / 200 : ℝ) ^ (p - 17 / 4) ≤ Real.exp (-r * (p - 17 / 4)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 147 / 200)]
  exact Real.exp_le_exp.mpr (by nlinarith only [log_curvature_eta_upper, hr, hp])

theorem total_positive_scalar_budget {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (23 / 40 : ℝ) * ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4) <
      (1 / cyclicConstant p) * (p - 1) /
        (6 * ((3 : ℝ) ^ (-(1 / p))) ^ 2) := by
  let h : ℝ := (17 / 4 : ℝ) / p
  let E : ℝ := Real.exp (-(193 / 1000 : ℝ) * (p - 17 / 4))
  let a : ℝ := (3 : ℝ) ^ (-(1 / p))
  have hp0 : 0 < p := by linarith
  have hh : 0 < h := by dsimp only [h]; positivity
  have hE : 0 < E := Real.exp_pos _
  have hs : 0 ≤ (p - 1) / 6 := by linarith
  have hlow := cyclic_reciprocal_div_a_pow_lower hp 2
  norm_num only [Nat.cast_ofNat, show (67 / 1000 : ℝ) + (2 : ℝ) * (63 / 1000 : ℝ) =
    (193 / 1000 : ℝ) by norm_num] at hlow
  have heta := curvature_eta_decay hp (by norm_num : (193 / 1000 : ℝ) ≤ 3 / 10)
  change (147 / 200 : ℝ) ^ (p - 17 / 4) ≤ E at heta
  have hleft := mul_le_mul_of_nonneg_left heta (by positivity : 0 ≤ (23 / 40 : ℝ) * h)
  have hanchor := mul_lt_mul_of_pos_right total_positive_anchor (mul_pos hh hE)
  have hmiddle := mul_le_mul_of_nonneg_right (show (13 / 4 : ℝ) ≤ p - 1 by linarith)
    (by positivity : 0 ≤ (317 / 500 : ℝ) / (6 * (309 / 400 : ℝ) ^ 2) * h * E)
  have hlast := mul_le_mul_of_nonneg_left hlow hs
  change (23 / 40 : ℝ) * h * (147 / 200 : ℝ) ^ (p - 17 / 4) < _
  change _ ≤ (p - 1) / 6 * ((1 / cyclicConstant p) / a ^ 2) at hlast
  have ha : 0 < a := by dsimp only [a]; positivity
  have he : (p - 1) / 6 * ((1 / cyclicConstant p) / a ^ 2) =
      (1 / cyclicConstant p) * (p - 1) / (6 * a ^ 2) := by
    field_simp [ha.ne'] <;> ring
  rw [he] at hlast
  nlinarith only [hleft, hanchor, hmiddle, hlast]

end HlawkaSchatten.AboveExponent.UpperRay
