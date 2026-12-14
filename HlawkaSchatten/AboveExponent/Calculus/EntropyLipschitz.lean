/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.EntropyDualGradient
public import HlawkaSchatten.AboveExponent.Calculus.EntropyGradient
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.MeanInequalities

/-!
# Global Lipschitz transport of the actual centered entropy norm

Segments through the zero vector are handled by the original value
bound and exact norm homogeneity. All other segments use actual derivatives.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set

private theorem entropy_dual_pairing {p : ℝ} (hp : 1 < p) (a b : Fin 3 → ℝ) :
    |∑ i, a i * b i| ≤ lpNorm (p / (p - 1)) a * lpNorm p b := by
  have hc : p.HolderConjugate (p / (p - 1)) := .conjExponent hp
  have hu := Real.inner_le_Lp_mul_Lq Finset.univ a b hc.symm
  have hl := Real.inner_le_Lp_mul_Lq Finset.univ (-a) b hc.symm
  have hu' : (∑ i, a i * b i) ≤ lpNorm (p / (p - 1)) a * lpNorm p b := by
    simpa only [lpNorm, Real.norm_eq_abs] using hu
  have hl' : -(∑ i, a i * b i) ≤ lpNorm (p / (p - 1)) a * lpNorm p b := by
    simpa only [lpNorm, Real.norm_eq_abs, Pi.neg_apply, abs_neg, neg_mul,
      Finset.sum_neg_distrib] using hl
  exact abs_le.mpr ⟨by linarith only [hl'], hu'⟩

private theorem entropy_line_hasDerivAt {p : ℝ}
    (hp : p ∈ Icc (27 / 10 : ℝ) (17 / 4)) (x v : Fin 3 → ℝ) (t : ℝ)
    (ht : x + t • v ≠ 0) :
    HasDerivAt (fun s : ℝ => centeredEntropyNorm p (x + s • v))
      (∑ i, centeredEntropyGradient p (x + t • v) i * v i) t := by
  have h0 := centeredEntropyNorm_hasDerivAt_line hp ht v
  have h0' : HasDerivAt (fun s : ℝ => centeredEntropyNorm p ((x + t • v) + s • v))
      (∑ i, centeredEntropyGradient p (x + t • v) i * v i) (t - t) := by
    simpa only [sub_self] using h0
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).sub_const t
  have hh := h0'.comp (h := fun s : ℝ => s - t) t hshift
  convert! hh using 1
  · funext s
    congr 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_def, id_eq]
    ring
  · simp

/-- The global transport includes every signed segment and all zero coordinates. -/
theorem centeredEntropyNorm_lipschitz {p : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) (x y : Fin 3 → ℝ) :
    |centeredEntropyNorm p x - centeredEntropyNorm p y| ≤
      ((13 / 20 : ℝ) * p + 53 / 100) * lpNorm p (x - y) := by
  have hp1 : 1 < p := by linarith only [hp.1]
  have hp0 : 0 < p := by linarith only [hp1]
  let v : Fin 3 → ℝ := y - x
  let L : ℝ := (13 / 20 : ℝ) * p + 53 / 100
  have hL : (11 / 20 : ℝ) ≤ L := by dsimp only [L]; linarith only [hp.1]
  have hNV : lpNorm p (x - y) = lpNorm p v := by
    have he : x - y = -(y - x) := by
      ext i
      change x i - y i = -(y i - x i)
      ring
    rw [he, lpNorm_neg]
  change |centeredEntropyNorm p x - centeredEntropyNorm p y| ≤ L * lpNorm p (x - y)
  rw [hNV]
  by_cases hzero : ∃ t ∈ Icc (0 : ℝ) 1, x + t • v = 0
  · obtain ⟨t, ht, hzt⟩ := hzero
    have hx : x = (-t) • v := by
      ext i
      have hcoord := congrFun hzt i
      change x i + t * v i = 0 at hcoord
      change x i = -t * v i
      linarith only [hcoord]
    have hy : y = (1 - t) • v := by
      calc
        y = x + v := by
          ext i
          change y i = x i + (y i - x i)
          ring
        _ = (1 - t) • v := by
          rw [hx]
          ext i
          change -t * v i + v i = (1 - t) * v i
          ring
    have hnorm : lpNorm p x + lpNorm p y = lpNorm p v := by
      rw [hx, hy, lpNorm_smul hp0, lpNorm_smul hp0, abs_neg,
        abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      ring
    calc
      _ ≤ |centeredEntropyNorm p x| + |centeredEntropyNorm p y| := abs_sub _ _
      _ ≤ (11 / 20 : ℝ) * lpNorm p x + (11 / 20 : ℝ) * lpNorm p y :=
        add_le_add (centeredEntropyNorm_abs_le hp0 x) (centeredEntropyNorm_abs_le hp0 y)
      _ = (11 / 20 : ℝ) * lpNorm p v := by rw [← mul_add, hnorm]
      _ ≤ L * lpNorm p v := mul_le_mul_of_nonneg_right hL (lpNorm_nonneg p v)
  · let g : ℝ → ℝ := fun t => centeredEntropyNorm p (x + t • v)
    let d : ℝ → ℝ := fun t => ∑ i, centeredEntropyGradient p (x + t • v) i * v i
    have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (d t) t := by
      apply entropy_line_hasDerivAt hp x v t
      intro he
      exact hzero ⟨t, ht, he⟩
    have hbound (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : ‖d t‖ ≤ L * lpNorm p v := by
      rw [Real.norm_eq_abs]
      exact (entropy_dual_pairing hp1 (centeredEntropyGradient p (x + t • v)) v).trans
        (mul_le_mul_of_nonneg_right (centeredEntropyGradient_dual_bound hp _) (lpNorm_nonneg p v))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc (0 : ℝ) 1)
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    have hpath1 : x + (1 : ℝ) • v = y := by
      ext i
      change x i + 1 * (y i - x i) = y i
      ring
    have hh : |centeredEntropyNorm p y - centeredEntropyNorm p x| ≤ L * lpNorm p v := by
      simpa only [g, zero_smul, add_zero, hpath1, sub_zero, Real.norm_eq_abs, abs_one,
        mul_one] using hmv
    simpa only [abs_sub_comm] using hh

end HlawkaSchatten.AboveExponent
