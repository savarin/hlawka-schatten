module

public import HlawkaSchatten.DiagonalConstruction.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! The two-equal-coordinate Holder lower bound in Appendix Q6. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

theorem holder_two_plus_parameter {p q A b t : ℝ} (hpq : p.HolderConjugate q)
    (hA : 0 < A) (hb : 0 ≤ b) (hbA : b ≤ A) (ht : 0 ≤ t) :
    (2 : ℝ) ^ (1 / p) * (A ^ q - b ^ q) ^ (1 / q) + b * t ≤
      A * (2 + t ^ p) ^ (1 / p) := by
  have hD : 0 ≤ A ^ q - b ^ q :=
    sub_nonneg.mpr (Real.rpow_le_rpow hb hbA hpq.symm.nonneg)
  have hhalf : 0 ≤ (A ^ q - b ^ q) / 2 := div_nonneg hD (by norm_num)
  let c : ℝ := ((A ^ q - b ^ q) / 2) ^ (1 / q)
  have hc : 0 ≤ c := Real.rpow_nonneg hhalf _
  have hcpow : c ^ q = (A ^ q - b ^ q) / 2 := by
    dsimp only [c]
    rw [← Real.rpow_mul hhalf]
    rw [show (1 / q) * q = 1 by field_simp [hpq.symm.ne_zero], Real.rpow_one]
  let X : Fin 3 → ℝ := fun i => if i = 2 then t else 1
  let Y : Fin 3 → ℝ := fun i => if i = 2 then b else c
  have hX : lpNorm p X = (2 + t ^ p) ^ (1 / p) := by
    norm_num [lpNorm, X, Fin.sum_univ_three, abs_of_nonneg ht]
  have hYsum : (∑ i, |Y i| ^ q) = A ^ q := by
    simp only [Y, Fin.sum_univ_three]
    norm_num [abs_of_nonneg hb, abs_of_nonneg hc]
    nlinarith only [hcpow]
  have hY : lpNorm q Y = A := by
    unfold lpNorm
    simp only [Real.norm_eq_abs]
    rw [hYsum, ← Real.rpow_mul hA.le]
    rw [show q * (1 / q) = 1 by field_simp [hpq.symm.ne_zero], Real.rpow_one]
  have hpair : (∑ i, X i * Y i) = 2 * c + b * t := by
    norm_num [X, Y, Fin.sum_univ_three] <;> ring
  have hholder : (∑ i, X i * Y i) ≤ lpNorm p X * lpNorm q Y := by
    simpa only [lpNorm, Real.norm_eq_abs] using
      Real.inner_le_Lp_mul_Lq Finset.univ X Y hpq
  rw [hpair, hX, hY] at hholder
  have hinv : 1 / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
  have htwo : (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (1 / q) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hinv, Real.rpow_one]
  have htwo_ne : (2 : ℝ) ^ (1 / q) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hcvalue : 2 * c = (2 : ℝ) ^ (1 / p) * (A ^ q - b ^ q) ^ (1 / q) := by
    calc
      2 * c = 2 * ((A ^ q - b ^ q) ^ (1 / q) / (2 : ℝ) ^ (1 / q)) := by
        dsimp only [c]
        rw [Real.div_rpow hD (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ((2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (1 / q)) *
          ((A ^ q - b ^ q) ^ (1 / q) / (2 : ℝ) ^ (1 / q)) := by rw [htwo]
      _ = _ := by field_simp [htwo_ne] <;> ring
  rw [hcvalue] at hholder
  nlinarith only [hholder]

end HlawkaSchatten.AboveExponent.UpperRay
