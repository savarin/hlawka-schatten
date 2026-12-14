/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.PowerRemainder
public import HlawkaSchatten.AboveExponent.Comparison.Costs

/-!
# Exact weighted forward and reverse support costs

The scalar chord may cross zero and its endpoints may agree. This
module proves identities, not a sign or curvature lower bound.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus

noncomputable def skewPowerRemainder (p v x y : ℝ) : ℝ :=
  powerRemainder p x y - v * powerRemainder p y x

theorem skewPowerRemainder_integral {p : ℝ} (hp : 2 < p) (v x y : ℝ) :
    skewPowerRemainder p v x y =
      (p - 1) * ∫ t in (0 : ℝ)..1,
        (1 - (1 + v) * t) * |y + t * (x - y)| ^ (p - 2) := by
  let F : ℝ → ℝ := fun t => (1 - t) * |y + t * (x - y)| ^ (p - 2)
  let G : ℝ → ℝ := fun t => t * |y + t * (x - y)| ^ (p - 2)
  have hb : Continuous (fun t : ℝ => |y + t * (x - y)| ^ (p - 2)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
      (fun _ => Or.inr (by linarith))
  have hF : IntervalIntegrable F MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul hb).intervalIntegrable _ _
  have hG : IntervalIntegrable G MeasureTheory.volume 0 1 :=
    (continuous_id.mul hb).intervalIntegrable _ _
  have hreverse : (∫ t in (0 : ℝ)..1,
      (1 - t) * |x + t * (y - x)| ^ (p - 2)) = ∫ t in (0 : ℝ)..1, G t := by
    calc
      _ = ∫ t in (0 : ℝ)..1, G (1 - t) := by
        apply intervalIntegral.integral_congr
        intro t _ht
        dsimp only [G]
        rw [show x + t * (y - x) = y + (1 - t) * (x - y) by ring]
      _ = _ := by
        simpa only [sub_self, sub_zero] using
          (intervalIntegral.integral_comp_sub_left G (a := (0 : ℝ)) (b := 1) 1)
  unfold skewPowerRemainder powerRemainder
  rw [hreverse]
  calc
    _ = (p - 1) * ((∫ t in (0 : ℝ)..1, F t) - ∫ t in (0 : ℝ)..1, v * G t) := by
      rw [intervalIntegral.integral_const_mul]
      dsimp only [F]
      ring
    _ = (p - 1) * ∫ t in (0 : ℝ)..1, F t - v * G t := by
      rw [intervalIntegral.integral_sub hF (hG.const_mul v)]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _ht
      dsimp only [F, G]
      ring

theorem sum_skewPowerRemainder_eq_unitDefects {p : ℝ} (hp : 2 < p)
    (v : ℝ) (X Y : Fin 3 → ℝ)
    (hX : powerSum p X = 1) (hY : powerSum p Y = 1) :
    (∑ m, skewPowerRemainder p v (X m) (Y m) * (X m - Y m) ^ 2) =
      (1 - powerPair p Y X) - v * (1 - powerPair p X Y) := by
  have hf := sum_powerRemainder_eq_unitDefect hp X Y hX hY
  have hr := sum_powerRemainder_eq_unitDefect hp Y X hY hX
  calc
    _ = ∑ m, (powerRemainder p (X m) (Y m) * (X m - Y m) ^ 2 -
        v * (powerRemainder p (Y m) (X m) * (Y m - X m) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro m _
      unfold skewPowerRemainder
      ring
    _ = (∑ m, powerRemainder p (X m) (Y m) * (X m - Y m) ^ 2) -
        v * (∑ m, powerRemainder p (Y m) (X m) * (Y m - X m) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [hf, hr]

theorem normSupportDefect_eq_normalized {p : ℝ} (hp : 2 < p)
    (x y : Fin 3 → ℝ) (hx : 0 < lpNorm p x) (hy : 0 < lpNorm p y) :
    normSupportDefect p x y = lpNorm p x *
      (1 - powerPair p (fun m => y m / lpNorm p y) (fun m => x m / lpNorm p x)) := by
  unfold normSupportDefect powerPair powerGradient
  rw [mul_sub, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  field_simp [hx.ne', hy.ne']

end HlawkaSchatten.AboveExponent
