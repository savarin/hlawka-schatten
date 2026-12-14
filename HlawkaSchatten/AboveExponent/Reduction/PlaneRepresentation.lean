/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.PlaneIntegrable
public import HlawkaSchatten.AboveExponent.Reduction.PlaneAsymptotics
public import HlawkaSchatten.DiagonalConstruction.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# The two-coordinate norm as an integral of absolute linear forms

The two half-lines follow from an explicit antiderivative and its limit.
The total density mass handles the zero second coordinate separately.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory Set Filter
open scoped Topology

private theorem density_neg (p t : ℝ) : planeDensity p (-t) = planeDensity p t := by
  simp only [planeDensity, abs_neg]

private noncomputable def rightPrimitive (p r t : ℝ) : ℝ :=
  ((t - r) * planeSlope p t - planePhi p t) / 2

private theorem rightPrimitive_deriv {p : ℝ} (hp : 2 < p) (r t : ℝ) :
    HasDerivAt (rightPrimitive p r) ((t - r) * planeDensity p t) t := by
  have hd := ((((hasDerivAt_id t).sub_const r).mul (hasDerivAt_planeSlope hp t)).sub
    (hasDerivAt_planePhi hp t)).div_const 2
  convert! hd using 1
  simp only [id_eq]
  ring

private theorem rightPrimitive_limit {p : ℝ} (hp : 2 < p) (r : ℝ) :
    Tendsto (rightPrimitive p r) atTop (𝓝 (-r / 2)) := by
  have hf : rightPrimitive p r = fun t : ℝ =>
      (-(planePhi p t - t * planeSlope p t) - r * planeSlope p t) / 2 := by
    funext t
    unfold rightPrimitive
    ring
  rw [hf]
  have h := ((tendsto_planePhi_sub_mul_planeSlope_atTop hp).neg.sub
    ((tendsto_planeSlope_atTop hp).const_mul r)).div_const 2
  simpa only [neg_zero, mul_one, zero_sub] using h

private theorem right_moment {p : ℝ} (hp : 2 < p) (r : ℝ) :
    (∫ t in Ioi r, (t - r) * planeDensity p t) = (planePhi p r - r) / 2 := by
  have hi0 : IntegrableOn (fun t : ℝ => |r - t| * planeDensity p t) (Ioi r) := by
    simpa only [mul_one] using (integrable_planeDensity_abs hp r 1).integrableOn
  have hi : IntegrableOn (fun t : ℝ => (t - r) * planeDensity p t) (Ioi r) := by
    refine hi0.congr_fun ?_ measurableSet_Ioi
    intro t ht
    change |r - t| * planeDensity p t = (t - r) * planeDensity p t
    rw [abs_of_neg (sub_neg.mpr ht)]
    ring
  calc
    (∫ t in Ioi r, (t - r) * planeDensity p t) =
        -r / 2 - rightPrimitive p r r :=
      integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t _ => rightPrimitive_deriv hp r t) hi (rightPrimitive_limit hp r)
    _ = _ := by unfold rightPrimitive; ring

private theorem density_integrable {p : ℝ} (hp : 2 < p) : Integrable (planeDensity p) := by
  simpa only [mul_zero, sub_zero, abs_one, one_mul] using
    (integrable_planeDensity_abs hp 1 0)

private theorem right_mass {p : ℝ} (hp : 2 < p) :
    (∫ t in Ioi (0 : ℝ), planeDensity p t) = 1 / 2 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => planeSlope p s / 2)
      (planeDensity p t) t := by
    convert! (hasDerivAt_planeSlope hp t).div_const 2 using 1; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun t _ => hd t) (density_integrable hp).integrableOn
    ((tendsto_planeSlope_atTop hp).div_const 2)
  simpa [planeSlope] using h

private theorem density_mass {p : ℝ} (hp : 2 < p) :
    (∫ t : ℝ, planeDensity p t) = 1 := by
  have hl : (∫ t in Iic (0 : ℝ), planeDensity p t) = 1 / 2 := by
    calc
      (∫ t in Iic (0 : ℝ), planeDensity p t) =
          ∫ t in Iic (0 : ℝ), planeDensity p (-t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _
        change planeDensity p t = planeDensity p (-t)
        rw [density_neg]
      _ = ∫ t in Ioi (0 : ℝ), planeDensity p t := by
        simpa only [neg_zero] using integral_comp_neg_Iic 0 (planeDensity p)
      _ = 1 / 2 := right_mass hp
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (density_integrable hp).integrableOn (density_integrable hp).integrableOn,
    hl, right_mass hp]
  norm_num

private theorem absolute_moment {p : ℝ} (hp : 2 < p) (r : ℝ) :
    (∫ t : ℝ, |r - t| * planeDensity p t) = planePhi p r := by
  have hi : Integrable (fun t : ℝ => |r - t| * planeDensity p t) := by
    simpa only [mul_one] using integrable_planeDensity_abs hp r 1
  have hr : (∫ t in Ioi r, |r - t| * planeDensity p t) =
      (planePhi p r - r) / 2 := by
    calc
      (∫ t in Ioi r, |r - t| * planeDensity p t) =
          ∫ t in Ioi r, (t - r) * planeDensity p t := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change |r - t| * planeDensity p t = (t - r) * planeDensity p t
        rw [abs_of_neg (sub_neg.mpr ht)]
        ring
      _ = _ := right_moment hp r
  have hl : (∫ t in Iic r, |r - t| * planeDensity p t) =
      (planePhi p r + r) / 2 := by
    calc
      (∫ t in Iic r, |r - t| * planeDensity p t) =
          ∫ t in Iic r, ((-t) + r) * planeDensity p (-t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        change |r - t| * planeDensity p t = (-t + r) * planeDensity p (-t)
        rw [density_neg, abs_of_nonneg (sub_nonneg.mpr ht)]
        ring
      _ = ∫ t in Ioi (-r), (t + r) * planeDensity p t :=
        integral_comp_neg_Iic r (fun t : ℝ => (t + r) * planeDensity p t)
      _ = (planePhi p (-r) + r) / 2 := by
        simpa only [sub_neg_eq_add] using right_moment hp (-r)
      _ = _ := by simp only [planePhi, abs_neg]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := r),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
    hl, hr]
  ring

private theorem norm_slice (p r : ℝ) :
    lpNorm p (![r, 1] : Fin 2 → ℝ) = planePhi p r := by
  simp [DiagonalConstruction.lpNorm, planePhi, Fin.sum_univ_two, Real.norm_eq_abs, add_comm]

private theorem norm_axis {p : ℝ} (hp : 0 < p) (x : ℝ) :
    lpNorm p (![x, 0] : Fin 2 → ℝ) = |x| := by
  calc
    lpNorm p (![x, 0] : Fin 2 → ℝ) = (|x| ^ p) ^ (1 / p) := by
      simp [DiagonalConstruction.lpNorm, Fin.sum_univ_two, Real.norm_eq_abs, hp.ne']
    _ = |x| := by
      rw [← Real.rpow_mul (abs_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem lpNorm_finTwo_eq_integral {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    lpNorm p (![x, y] : Fin 2 → ℝ) =
      ∫ t : ℝ, |x - t * y| * planeDensity p t := by
  have hp0 : 0 < p := by linarith
  by_cases hy : y = 0
  · subst y
    simp only [mul_zero, sub_zero]
    rw [integral_const_mul, density_mass hp, mul_one, norm_axis hp0]
  · have hv : (![x, y] : Fin 2 → ℝ) = y • (![x / y, 1] : Fin 2 → ℝ) := by
      ext i
      fin_cases i <;> simp [smul_eq_mul, hy, div_eq_mul_inv, mul_left_comm]
    have hf : (fun t : ℝ => |x - t * y| * planeDensity p t) =
        fun t : ℝ => |y| * (|x / y - t| * planeDensity p t) := by
      funext t
      have ha : |x - t * y| = |y| * |x / y - t| := by
        rw [← abs_mul]
        congr 1
        field_simp [hy]
      rw [ha]
      ring
    rw [hf, integral_const_mul, absolute_moment hp (x / y), hv, lpNorm_smul hp0, norm_slice]

end HlawkaSchatten.AboveExponent
