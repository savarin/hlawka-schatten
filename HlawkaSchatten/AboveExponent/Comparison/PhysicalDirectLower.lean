/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Comparison.PhysicalDirect

/-!
# Direct curvature with the original certified lower coordinates

Each coordinate uses the original closed exponent-cell minimum. Summing
the exact skew support identity retains the physical length factors.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set

private theorem direct_lower_coordinate_le_one {p : ℝ} (hp : 0 < p)
    (Z : Fin 3 → ℝ) (hZ : ∀ i, 0 ≤ Z i) (hZp : powerSum p Z = 1) (i : Fin 3) :
    Z i ≤ 1 := by
  have hh : |Z i| ^ p ≤ powerSum p Z :=
    Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (Z j)) p) (Finset.mem_univ i)
  rw [hZp, abs_of_nonneg (hZ i)] at hh
  have hh' : (Z i) ^ p ≤ (1 : ℝ) ^ p := by simpa only [Real.one_rpow] using hh
  exact (Real.rpow_le_rpow_iff (hZ i) (by norm_num : (0 : ℝ) ≤ 1) hp).mp hh'

theorem skewSupport_physical_direct_cell_lower {p e E v n m A theta : ℝ}
    (he : 3 ≤ e) (hep : e ≤ p) (hpE : p ≤ E)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hmean : v * (p - 2) < 2)
    (hn : 0 < n) (hm : 0 < m) (hA : 0 ≤ A) (hratio : v * n = theta * m)
    (X Y Y0 k : Fin 3 → ℝ) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 < Y i)
    (hY0 : ∀ i, 0 < Y0 i) (hY0Y : ∀ i, Y0 i ≤ Y i)
    (hXp : powerSum p X = 1) (hYp : powerSum p Y = 1)
    (hk : ∀ i, k i ≤ min ((p - 1 - v) * (Y0 i) ^ (p - 2) / p)
      ((p - 1) * (powerRemainder E 1 (Y0 i) / (E - 1) -
        v * (powerRemainder e (Y0 i) 1 / (e - 1))))) :
    ∃ f : ℝ, (∑ i, (A * k i / n) * (n * (X i - Y i) - f * Y i) ^ 2) ≤
      A * (normSupportDefect p (n • X) (m • Y) -
        theta * normSupportDefect p (m • Y) (n • X)) := by
  have hp : 3 ≤ p := le_trans he hep
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hscalar (i : Fin 3) : k i ≤ skewPowerRemainder p v (X i) (Y i) := by
    apply (hk i).trans
    exact skewPowerRemainder_direct_cell he hep hpE hv0 hv1 hmean (hX i)
      (direct_lower_coordinate_le_one hp0 X hX hXp i) (hY0 i) (hY0Y i)
      (direct_lower_coordinate_le_one hp0 Y (fun j => (hY j).le) hYp i)
  have hs : (∑ i, k i * (X i - Y i) ^ 2) ≤
      ∑ i, skewPowerRemainder p v (X i) (Y i) * (X i - Y i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _hi
    exact mul_le_mul_of_nonneg_right (hscalar i) (sq_nonneg _)
  have hcost := sum_skewPowerRemainder_eq_unitDefects hp2 v X Y hXp hYp
  refine ⟨0, ?_⟩
  have heq : (∑ i, (A * k i / n) * (n * (X i - Y i) - 0 * Y i) ^ 2) =
      A * n * (∑ i, k i * (X i - Y i) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    field_simp [hn.ne']
    <;> ring
  rw [heq]
  calc
    _ ≤ A * n * (∑ i, skewPowerRemainder p v (X i) (Y i) * (X i - Y i) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hA hn.le)
    _ = A * n * ((1 - powerPair p Y X) - v * (1 - powerPair p X Y)) := by rw [hcost]
    _ = _ := by
      rw [normSupportDefect_of_unit_smul hp2 hn hm X Y hXp hYp,
        normSupportDefect_of_unit_smul hp2 hm hn Y X hYp hXp]
      have hscale := congrArg (fun t : ℝ => A * t * (1 - powerPair p X Y)) hratio
      nlinarith only [hscale]

end HlawkaSchatten.AboveExponent
