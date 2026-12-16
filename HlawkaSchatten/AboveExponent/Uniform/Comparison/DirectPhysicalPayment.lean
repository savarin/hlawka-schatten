/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PhysicalPayment
public import HlawkaSchatten.AboveExponent.Uniform.Analysis.QuadraticPayment

/-! Direct coordinate curvature pays a physical endpoint with the legitimate shift zero. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

theorem nonnegative_unit_coordinate_le_one {p : ℝ} (hp : 0 < p)
    (X : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hXp : powerSum p X = 1) (i : Fin 3) :
    X i ≤ 1 := by
  have hsum : ∑ j, (X j) ^ p = 1 := by
    convert hXp using 1
    unfold powerSum
    apply Finset.sum_congr rfl
    intro j _hj
    rw [abs_of_nonneg (hX j)]
  have hle : (X i) ^ p ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hX j) p) (Finset.mem_univ i)
  by_contra hn
  have hgt := Real.one_lt_rpow (lt_of_not_ge hn) hp
  linarith only [hle, hgt]

theorem physical_payment_of_direct_curvature {p n m A theta w : ℝ}
    (hp : 2 < p) (hn : 0 < n) (hm : 0 < m) (hratio : w * n = theta * m)
    (c X Y : Fin 3 → ℝ) (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hprice : ∀ i, c i ≤ (A / n) * skewPowerRemainder p w (X i) (Y i)) :
    uniformPhysicalPayment p A theta m n c X Y := by
  refine ⟨0, ?_⟩
  simp only [zero_mul, sub_zero]
  calc
    _ ≤ ∑ i, ((A / n) * skewPowerRemainder p w (X i) (Y i)) * (n * (X i - Y i)) ^ 2 :=
      quadratic_coordinate_payment c (fun i => (A / n) * skewPowerRemainder p w (X i) (Y i))
        (fun i => n * (X i - Y i)) hprice
    _ = A * n * (∑ i, skewPowerRemainder p w (X i) (Y i) * (X i - Y i) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      field_simp [hn.ne']
      <;> ring
    _ = A * n * ((1 - powerPair p Y X) - w * (1 - powerPair p X Y)) := by
      rw [sum_skewPowerRemainder_eq_unitDefects hp w X Y hXp hYp]
    _ = _ := by
      rw [normSupportDefect_of_unit_smul hp hn hm X Y hXp hYp,
        normSupportDefect_of_unit_smul hp hm hn Y X hYp hXp]
      have hscale := congrArg (fun t : ℝ => A * t * (1 - powerPair p X Y)) hratio
      nlinarith only [hscale]

end HlawkaSchatten.AboveExponent.Uniform
