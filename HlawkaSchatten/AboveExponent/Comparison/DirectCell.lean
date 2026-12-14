/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Comparison.DirectCurvature

/-!
# Original direct curvature on an exponent cell

The normalized power remainder decreases with its exponent on positive
chords below one. Both exponent endpoints and the diagonal are included.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set

private theorem normalizedRemainder_antitone {e E x y : ℝ}
    (he : 3 ≤ e) (heE : e ≤ E) (hx : 0 < x) (hx1 : x ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) :
    powerRemainder E x y / (E - 1) ≤ powerRemainder e x y / (e - 1) := by
  have he2 : 2 < e := by linarith
  have hE2 : 2 < E := by linarith
  have hi (a : ℝ) (ha : 2 < a) :
      IntervalIntegrable (fun t : ℝ => (1 - t) * |y + t * (x - y)| ^ (a - 2))
        MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))
  unfold powerRemainder
  rw [mul_div_cancel_left₀ _ (by linarith : E - 1 ≠ 0),
    mul_div_cancel_left₀ _ (by linarith : e - 1 ≠ 0)]
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hi E hE2) (hi e he2)
  intro t ht
  have hbase : 0 < y + t * (x - y) := by
    by_cases ht0 : t = 0
    · simpa only [ht0, zero_mul, add_zero] using hy
    · have htP : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hpos := mul_pos htP hx
      have hn := mul_nonneg (sub_nonneg.mpr ht.2) hy.le
      nlinarith only [hpos, hn]
  have hbase1 : y + t * (x - y) ≤ 1 := by
    have hleft := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hy1)
    have hright := mul_nonneg ht.1 (sub_nonneg.mpr hx1)
    nlinarith only [hleft, hright]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  rw [abs_of_pos hbase]
  exact Real.rpow_le_rpow_of_exponent_ge hbase hbase1 (by linarith)

theorem skewPowerRemainder_direct_cell {p e E v x y Y : ℝ}
    (he : 3 ≤ e) (hep : e ≤ p) (hpE : p ≤ E)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hmean : v * (p - 2) < 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hY : 0 < Y) (hYy : Y ≤ y) (hy1 : y ≤ 1) :
    min ((p - 1 - v) * Y ^ (p - 2) / p)
      ((p - 1) * (powerRemainder E 1 Y / (E - 1) -
        v * (powerRemainder e Y 1 / (e - 1)))) ≤ skewPowerRemainder p v x y := by
  have hp : 3 ≤ p := le_trans he hep
  have hY1 : Y ≤ 1 := le_trans hYy hy1
  have hf := normalizedRemainder_antitone hp hpE (by norm_num : (0 : ℝ) < 1)
    (le_refl (1 : ℝ)) hY hY1
  have hr := normalizedRemainder_antitone he hep hY hY1
    (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ))
  have hc : (p - 1) * (powerRemainder E 1 Y / (E - 1) -
      v * (powerRemainder e Y 1 / (e - 1))) ≤ skewPowerRemainder p v 1 Y := by
    calc
      _ ≤ (p - 1) * (powerRemainder p 1 Y / (p - 1) -
          v * (powerRemainder p Y 1 / (p - 1))) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hf (mul_le_mul_of_nonneg_left hr hv0))
          (by linarith)
      _ = _ := by
        unfold skewPowerRemainder
        field_simp [show p - 1 ≠ 0 by linarith]
        <;> ring
  exact (min_le_min (le_refl _) hc).trans
    (skewPowerRemainder_direct hp hv0 hv1 hmean hx0 hx1 hY hYy hy1)

end HlawkaSchatten.AboveExponent
