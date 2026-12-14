/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.SmallPairTaylor
public import HlawkaSchatten.AboveExponent.Comparison.SmallPairSum
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Two-sided graph norm defects from exact scalar remainders

The segment stays in the common power ball by convexity. No integrability,
Hessian or Taylor identity is left as a hypothesis.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set MeasureTheory

private theorem graph_powerSum_segment_le {p B t : ℝ} (hp : 2 < p)
    (x y : Fin 2 → ℝ) (hx : 1 + powerSum p x ≤ B) (hy : 1 + powerSum p y ≤ B)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    1 + powerSum p (fun i => y i + t * (x i - y i)) ≤ B := by
  have hpoint (i : Fin 2) : |y i + t * (x i - y i)| ^ p ≤
      (1 - t) * |y i| ^ p + t * |x i| ^ p := by
    have ha : |y i + t * (x i - y i)| ≤ (1 - t) * |y i| + t * |x i| := by
      calc
        _ = |(1 - t) * y i + t * x i| := by congr 1; ring
        _ ≤ |(1 - t) * y i| + |t * x i| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2),
          abs_of_nonneg ht.1]
    have hc := (convexOn_rpow (by linarith : 1 ≤ p)).2
      (show |y i| ∈ Ici (0 : ℝ) from abs_nonneg _) (show |x i| ∈ Ici (0 : ℝ) from abs_nonneg _)
      (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    exact (Real.rpow_le_rpow (abs_nonneg _) ha (by linarith)).trans (by simpa using hc)
  have hs := Finset.sum_le_sum (fun i (_hi : i ∈ (Finset.univ : Finset (Fin 2))) => hpoint i)
  change 1 + (∑ i, |y i + t * (x i - y i)| ^ p) ≤ B
  have hs' : (∑ i, |y i + t * (x i - y i)| ^ p) ≤
      (1 - t) * powerSum p y + t * powerSum p x := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, powerSum] using hs
  have h0 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hy)
  have h1 := mul_nonneg ht.1 (sub_nonneg.mpr hx)
  nlinarith only [hs', h0, h1]

private theorem graph_powerQuad_integral {p : ℝ} (hp : 2 < p) (x y : Fin 2 → ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - t) * ((p - 1) *
      powerQuad p (fun i => y i + t * (x i - y i)) (fun i => x i - y i))) =
      ∑ i, powerRemainder p (x i) (y i) * (x i - y i) ^ 2 := by
  have hc (i : Fin 2) : Continuous (fun t : ℝ =>
      (1 - t) * |y i + t * (x i - y i)| ^ (p - 2)) :=
    (continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        fun _ => Or.inr (by linarith))
  simp only [powerQuad, Fin.sum_univ_two]
  have he (t : ℝ) : (1 - t) * ((p - 1) *
      (|y 0 + t * (x 0 - y 0)| ^ (p - 2) * (x 0 - y 0) ^ 2 +
       |y 1 + t * (x 1 - y 1)| ^ (p - 2) * (x 1 - y 1) ^ 2)) =
      (p - 1) * (((1 - t) * |y 0 + t * (x 0 - y 0)| ^ (p - 2)) * (x 0 - y 0) ^ 2) +
      (p - 1) * (((1 - t) * |y 1 + t * (x 1 - y 1)| ^ (p - 2)) * (x 1 - y 1) ^ 2) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add
    ((((hc 0).mul_const ((x 0 - y 0) ^ 2)).const_mul (p - 1)).intervalIntegrable 0 1)
    ((((hc 1).mul_const ((x 1 - y 1) ^ 2)).const_mul (p - 1)).intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  unfold powerRemainder
  ring

/-- The exact graph defect lies between the scalar energy and its original prefactor. -/
theorem lpNorm_graph_defect_bounds {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (x y : Fin 2 → ℝ) (hx : 1 + powerSum p x ≤ b ^ (-p))
    (hy : 1 + powerSum p y ≤ b ^ (-p)) :
    let v : Fin 3 → ℝ := ![1, y 0, y 1]
    let h : Fin 3 → ℝ := ![0, x 0 - y 0, x 1 - y 1]
    b ^ (2 * p - 1) * (∑ i, powerRemainder p (x i) (y i) * (x i - y i) ^ 2) ≤
        lpNorm p (v + h) - lpNorm p v - normSlope p v h ∧
      lpNorm p (v + h) - lpNorm p v - normSlope p v h ≤
        ∑ i, powerRemainder p (x i) (y i) * (x i - y i) ^ 2 := by
  dsimp only
  let v : Fin 3 → ℝ := ![1, y 0, y 1]
  let h : Fin 3 → ℝ := ![0, x 0 - y 0, x 1 - y 1]
  let H : ℝ → ℝ := fun t => normHessian p (v + t • h) h
  let Q : ℝ → ℝ := fun t => (p - 1) *
    powerQuad p (fun i => y i + t * (x i - y i)) (fun i => x i - y i)
  have he (t : ℝ) : v + t • h =
      (![1, y 0 + t * (x 0 - y 0), y 1 + t * (x 1 - y 1)] : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> simp [v, h]
  have hH : Continuous (fun t : ℝ => (1 - t) * H t) :=
    (continuous_const.sub continuous_id).mul (continuous_graph_normHessian hp v h rfl rfl)
  have hQ : Continuous (fun t : ℝ => (1 - t) * Q t) := by
    dsimp [Q, powerQuad]
    fun_prop (disch := right; linarith)
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      b ^ (2 * p - 1) * Q t ≤ H t ∧ H t ≤ Q t := by
    dsimp only [H, Q]
    rw [he]
    constructor
    · exact normHessian_graph_lower hp hb
        (fun i => y i + t * (x i - y i)) (fun i => x i - y i)
        (graph_powerSum_segment_le hp x y hx hy ht)
    · exact normHessian_graph_upper hp
        (fun i => y i + t * (x i - y i)) (fun i => x i - y i)
  have hlo := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((hQ.const_mul (b ^ (2 * p - 1))).intervalIntegrable 0 1) (hH.intervalIntegrable 0 1)
    (fun t ht => by
      have hbnd := mul_le_mul_of_nonneg_left (hbound t ht).1 (sub_nonneg.mpr ht.2)
      convert! hbnd using 1 <;> ring)
  have hhi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hH.intervalIntegrable 0 1) (hQ.intervalIntegrable 0 1)
    (fun t ht => mul_le_mul_of_nonneg_left (hbound t ht).2 (sub_nonneg.mpr ht.2))
  rw [intervalIntegral.integral_const_mul] at hlo
  have hI : (∫ t in (0 : ℝ)..1, (1 - t) * Q t) =
      ∑ i, powerRemainder p (x i) (y i) * (x i - y i) ^ 2 := graph_powerQuad_integral hp x y
  rw [hI] at hlo hhi
  have hT := lpNorm_graph_taylor hp v h rfl rfl
  constructor
  · exact hT.symm ▸ hlo
  · exact hT.symm ▸ hhi

end HlawkaSchatten.AboveExponent
