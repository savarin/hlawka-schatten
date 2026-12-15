/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.SeparationNormInterpolation
/-! # Original Q4 two-entry imbalance bound and norm-curve convexity -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- A true ratio bound for BOTH entries, proved by positive mixtures of the two endpoint vectors. -/
theorem separation_two_norm_ratio {r z a b : ℝ} (hr : 1 ≤ r) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hab : z * a ≤ b) (hba : z * b ≤ a) :
    lpNorm r (![a, b] : Fin 2 → ℝ) ≤
      ((a + b) / (1 + z)) * lpNorm r (![1, z] : Fin 2 → ℝ) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hD : 0 < 1 - z ^ 2 := by
    have hh := mul_pos (sub_pos.mpr hz1) (show 0 < 1 + z by linarith only [hz0])
    nlinarith only [hh]
  have hZ : 0 < 1 + z := by linarith only [hz0]
  let u := (a - z * b) / (1 - z ^ 2)
  let v := (b - z * a) / (1 - z ^ 2)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hba) hD.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hab) hD.le
  have hvec : (![a, b] : Fin 2 → ℝ) = u • ![1, z] + v • ![z, 1] := by
    ext i
    fin_cases i
    · change a = u * 1 + v * z
      dsimp only [u, v]
      field_simp
      <;> ring
    · change b = u * z + v * 1
      dsimp only [u, v]
      field_simp
      <;> ring
  have hsum : u + v = (a + b) / (1 + z) := by
    dsimp only [u, v]
    field_simp
    <;> ring
  have hswap : lpNorm r (![z, 1] : Fin 2 → ℝ) = lpNorm r (![1, z] : Fin 2 → ℝ) := by
    simp only [lpNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, add_comm]
  rw [hvec]
  calc
    _ ≤ lpNorm r (u • (![1, z] : Fin 2 → ℝ)) + lpNorm r (v • (![z, 1] : Fin 2 → ℝ)) :=
      lpNorm_add hr _ _
    _ = (u + v) * lpNorm r (![1, z] : Fin 2 → ℝ) := by
      rw [lpNorm_smul hr0, lpNorm_smul hr0, abs_of_nonneg hu, abs_of_nonneg hv, hswap]
      ring
    _ = _ := by rw [hsum]

/-- Exact convexity in the original tangent ratio; no sign restrictions or derivative premise. -/
theorem separation_two_norm_convex {r : ℝ} (hr : 1 ≤ r) :
    ConvexOn ℝ Set.univ (fun t : ℝ => lpNorm r (![1, t] : Fin 2 → ℝ)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hc := (convexOn_lpNorm (ι := Fin 2) (E := ℝ) hr).2
    (Set.mem_univ (![1, x] : Fin 2 → ℝ)) (Set.mem_univ (![1, y] : Fin 2 → ℝ)) ha hb hab
  have he : a • (![1, x] : Fin 2 → ℝ) + b • ![1, y] = ![1, a * x + b * y] := by
    ext i
    fin_cases i <;> simp [smul_eq_mul, hab]
  simpa only [he, smul_eq_mul] using hc

/-- The original interpolation weights are exactly H and 1-H for the conjugate exponent. -/
theorem separation_conjugate_parameters {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    1 < (p - 1) / (p - 2) ∧
    1 / ((p - 1) / (p - 2)) = (1 - (13 / 4 : ℝ) / (p - 1)) +
      ((13 / 4 : ℝ) / (p - 1)) / (13 / 9 : ℝ) := by
  have hs1 : 0 < p - 1 := by linarith only [hp]
  have hs2 : 0 < p - 2 := by linarith only [hp]
  constructor
  · exact (lt_div_iff₀ hs2).mpr (by linarith)
  · field_simp
    <;> ring

end HlawkaSchatten.AboveExponent.UpperRay
