/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.SmallPairDefect
public import HlawkaSchatten.AboveExponent.Comparison.GraphSupport

/-! # The original signed small-pair physical comparison

The estimate is a product inequality. It does not divide by the reverse
support defect or exclude a zero error vector.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus

/-- Original small-pair constant, including its multiplier on the entire maximum. -/
theorem normSupportDefect_small_pair_sq_le {p b C b0 r q : ℝ}
    (hp : 2 < p) (hpU : p ≤ 17 / 4) (hb : 0 < b) (hC : 0 < C) (hb0 : 0 < b0)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (x : Fin 2 → ℝ) (hx : ∀ i, |x i| ≤ q)
    (hballx : 1 + powerSum p x ≤ b0 ^ (-p))
    (hbally : 1 + powerSum p (fun _ : Fin 2 => r) ≤ b0 ^ (-p)) :
    let D := (if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) *
      max ((7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p)
        (if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
         else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)))
    let X : Fin 3 → ℝ := ![1, x 0, x 1]
    let Y : Fin 3 → ℝ := ![1, r, r]
    normSupportDefect p (b • X) (C • Y) ^ 2 ≤
      (D / (C * b0 ^ (2 * p - 1))) * normSupportDefect p (C • Y) (b • X) *
        (∑ i, (b * (x i - r)) ^ 2) := by
  dsimp only
  let D := (if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) *
    max ((7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p)
      (if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
       else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)))
  let y : Fin 2 → ℝ := fun _ => r
  let X : Fin 3 → ℝ := ![1, x 0, x 1]
  let Y : Fin 3 → ℝ := ![1, r, r]
  let A := normSupportDefect p X Y
  let B := normSupportDefect p Y X
  let E := ∑ i, powerRemainder p (x i) r * (x i - r) ^ 2
  let R := ∑ i, powerRemainder p r (x i) * (x i - r) ^ 2
  let Z := ∑ i, (x i - r) ^ 2
  have hpref : 0 < b0 ^ (2 * p - 1) := Real.rpow_pos_of_pos hb0 _
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ =>
    mul_nonneg (powerRemainder_nonneg (by linarith) _ _) (sq_nonneg _)
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ =>
    mul_nonneg (powerRemainder_nonneg (by linarith) _ _) (sq_nonneg _)
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hD : 0 ≤ D := by
    apply mul_nonneg
    · split_ifs <;> norm_num
    · apply le_trans _ (le_max_left _ _)
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (Real.rpow_nonneg hr _)) (by linarith)
  have hforward := lpNorm_graph_defect_bounds hp hb0 x y hballx hbally
  have hreverse := lpNorm_graph_defect_bounds hp hb0 y x hbally hballx
  have hf := normSupportDefect_graph hp (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) x y
  have hr' := normSupportDefect_graph hp (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) y x
  dsimp only at hforward hreverse
  simp only [one_smul, one_mul] at hf hr'
  rw [← hf] at hforward
  rw [← hr'] at hreverse
  have hAB : b0 ^ (2 * p - 1) * E ≤ A ∧ A ≤ E := by
    simpa only [A, E, X, Y, y] using hforward
  have hRB : b0 ^ (2 * p - 1) * R ≤ B := by
    simpa only [B, R, X, Y, y, sub_sq_comm] using hreverse.1
  have hA : 0 ≤ A := (mul_nonneg hpref.le hE).trans hAB.1
  have hAsq : A ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hA hAB.2 2
  have hscalar : E ^ 2 ≤ D * R * Z := by
    simpa only [E, D, R, Z] using sum_powerRemainder_small_pair_sq_le hp hpU hr hq x hx
  have hpaid : b0 ^ (2 * p - 1) * A ^ 2 ≤ D * B * Z := by
    calc
      _ ≤ b0 ^ (2 * p - 1) * (D * R * Z) :=
        mul_le_mul_of_nonneg_left (hAsq.trans hscalar) hpref.le
      _ = D * (b0 ^ (2 * p - 1) * R) * Z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRB hD) hZ
  rw [normSupportDefect_pos_smul (by linarith : 0 < p) hb hC,
    normSupportDefect_pos_smul (by linarith : 0 < p) hC hb]
  have hsum : (∑ i : Fin 2, (b * (x i - r)) ^ 2) = b ^ 2 * Z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [hsum]
  have heR : (D / (C * b0 ^ (2 * p - 1))) *
      (C * normSupportDefect p Y X) * (b ^ 2 * Z) =
      (b ^ 2 * D * B * Z) / b0 ^ (2 * p - 1) := by
    dsimp [B]
    field_simp [hC.ne', hpref.ne']
    <;> ring
  change (b * A) ^ 2 ≤ _
  rw [heR]
  apply (le_div_iff₀ hpref).2
  have hh := mul_le_mul_of_nonneg_left hpaid (sq_nonneg b)
  convert! hh using 1 <;> ring

end HlawkaSchatten.AboveExponent
