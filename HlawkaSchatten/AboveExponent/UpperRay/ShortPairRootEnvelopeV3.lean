module

public import HlawkaSchatten.DiagonalConstruction.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FinCases

/-! Actual two-coordinate norm envelope for the original short diagonal test. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set DiagonalConstruction

noncomputable def shortDiagonalEnvelope (x : ℝ) : ℝ :=
  lpNorm (13 / 4 : ℝ) (![ (639 / 1000 : ℝ) ^ (4 / 13 : ℝ) * x,
    (2 : ℝ) ^ (4 / 13 : ℝ) * (11 / 25 : ℝ)] : Fin 2 → ℝ)

theorem short_diagonal_envelope_nonneg (x : ℝ) : 0 ≤ shortDiagonalEnvelope x :=
  lpNorm_nonneg _ _

theorem short_diagonal_envelope_power {x : ℝ} (hx : 0 ≤ x) :
    shortDiagonalEnvelope x ^ (13 / 4 : ℝ) =
      (639 / 1000 : ℝ) * x ^ (13 / 4 : ℝ) + 2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) := by
  unfold shortDiagonalEnvelope
  rw [lpNorm_rpow (by norm_num : (0 : ℝ) < 13 / 4)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hx),
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num)),
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hx,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (by norm_num),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 639 / 1000),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem short_diagonal_envelope_convex : ConvexOn ℝ univ shortDiagonalEnvelope := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have he :
      (![ (639 / 1000 : ℝ) ^ (4 / 13 : ℝ) * (a * x + b * y),
        (2 : ℝ) ^ (4 / 13 : ℝ) * (11 / 25 : ℝ)] : Fin 2 → ℝ) =
      a • (![ (639 / 1000 : ℝ) ^ (4 / 13 : ℝ) * x,
        (2 : ℝ) ^ (4 / 13 : ℝ) * (11 / 25 : ℝ)] : Fin 2 → ℝ) +
      b • (![ (639 / 1000 : ℝ) ^ (4 / 13 : ℝ) * y,
        (2 : ℝ) ^ (4 / 13 : ℝ) * (11 / 25 : ℝ)] : Fin 2 → ℝ) := by
    ext i
    fin_cases i
    · simp [smul_eq_mul]
      ring
    · simp [smul_eq_mul]
      rw [← add_mul, hab, one_mul]
  change lpNorm (13 / 4 : ℝ) _ ≤ a * lpNorm (13 / 4 : ℝ) _ + b * lpNorm (13 / 4 : ℝ) _
  simp only [smul_eq_mul]
  rw [he]
  calc
    _ ≤ _ := lpNorm_add (by norm_num : (1 : ℝ) ≤ 13 / 4) _ _
    _ = _ := by rw [lpNorm_smul (by norm_num : (0 : ℝ) < 13 / 4),
      lpNorm_smul (by norm_num : (0 : ℝ) < 13 / 4), abs_of_nonneg ha, abs_of_nonneg hb]

theorem short_diagonal_envelope_mono : MonotoneOn shortDiagonalEnvelope (Ici 0) := by
  intro x hx y hy hxy
  apply (Real.rpow_le_rpow_iff (short_diagonal_envelope_nonneg x)
    (short_diagonal_envelope_nonneg y) (by norm_num : (0 : ℝ) < 13 / 4)).mp
  rw [short_diagonal_envelope_power hx, short_diagonal_envelope_power hy]
  have h := Real.rpow_le_rpow hx hxy (by norm_num : (0 : ℝ) ≤ 13 / 4)
  nlinarith only [h]

theorem short_diagonal_envelope_endpoint {w D : ℝ} (hw : 0 ≤ w) (hD : 0 ≤ D)
    (h : (639 / 1000 : ℝ) * w ^ (13 / 4 : ℝ) + 2 * (11 / 25 : ℝ) ^ (13 / 4 : ℝ) <
      (1361 / 1000 : ℝ) * D ^ (13 / 4 : ℝ)) :
    shortDiagonalEnvelope w < (1361 / 1000 : ℝ) ^ (4 / 13 : ℝ) * D := by
  apply (Real.rpow_lt_rpow_iff (short_diagonal_envelope_nonneg w)
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hD)
    (by norm_num : (0 : ℝ) < 13 / 4)).mp
  rw [short_diagonal_envelope_power hw,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hD,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1361 / 1000)]
  norm_num only [show (4 / 13 : ℝ) * (13 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  exact h

end HlawkaSchatten.AboveExponent.UpperRay
