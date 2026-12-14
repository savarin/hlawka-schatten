/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.TProjectionConvexity
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum

/-!
# Original T projection knots

The interior endpoint keeps its original affine diagonal lower bound.
Closed low and high projection intervals both retain the shared boundary.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

/-- The original affine lower bound at the sole interior T endpoint. -/
theorem one_ninth_affine_diagonal_lower {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) :
    (1 - (11 / 5 : ℝ) * (t - 1 / 2)) / 3 ≤ (1 / 9 : ℝ) ^ t := by
  have hb : (0 : ℝ) < 1 / 9 := by norm_num
  have hlog9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog : -(11 / 5 : ℝ) ≤ Real.log (1 / 9 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, hlog9]
    linarith only [Real.log_three_lt_d9]
  have hhalf : (1 / 9 : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
    have hn := Real.rpow_nonneg hb.le (1 / 2 : ℝ)
    have hsq : ((1 / 9 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 1 / 9 := by
      rw [pow_two, ← Real.rpow_add hb]
      norm_num
    nlinarith only [hsq, hn]
  have hsplit : (1 / 9 : ℝ) ^ t = (1 / 3 : ℝ) * (1 / 9 : ℝ) ^ (t - 1 / 2) := by
    rw [← hhalf, ← Real.rpow_add hb]
    congr 1
    ring
  have hexp := Real.add_one_le_exp (Real.log (1 / 9 : ℝ) * (t - 1 / 2))
  rw [← Real.rpow_def_of_pos hb (t - 1 / 2)] at hexp
  have hprod := mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr ht)
  rw [hsplit]
  nlinarith only [hexp, hprod]

/-- The original power split gives closed diagonal intervals, with no omitted shared endpoint. -/
theorem t_projection_diagonal_split {s h rho : ℝ} (hs : 0 < s)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    (h ^ s ≤ rho → h ∈ Set.Icc (0 : ℝ) (rho ^ (1 / s))) ∧
      (rho ≤ h ^ s → h ∈ Set.Icc (rho ^ (1 / s)) 1) := by
  have he : (h ^ s) ^ (1 / s) = h := by
    rw [← Real.rpow_mul hh.1, mul_one_div_cancel hs.ne', Real.rpow_one]
  constructor
  · intro hlo
    refine ⟨hh.1, ?_⟩
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hh.1 s) hlo (one_div_nonneg.mpr hs.le)
    rwa [he] at hp
  · intro hhi
    refine ⟨?_, hh.2⟩
    have hp := Real.rpow_le_rpow hrho.1 hhi (one_div_nonneg.mpr hs.le)
    rwa [he] at hp

/-- At every original endpoint the curve's s-power is its exact endpoint angular entry. -/
theorem tProjectionCurve_endpoint_power {s G rho : ℝ} (hs : 0 < s)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hrho : 0 ≤ rho) :
    tProjectionCurve s G (rho ^ (1 / s)) ^ s = G + (1 - G) * rho := by
  have he : (rho ^ (1 / s)) ^ s = rho := by
    rw [← Real.rpow_mul hrho, one_div_mul_cancel hs.ne', Real.rpow_one]
  have hbase : 0 ≤ G + (1 - G) * rho :=
    add_nonneg hG.1 (mul_nonneg (sub_nonneg.mpr hG.2) hrho)
  simp only [tProjectionCurve, he]
  rw [← Real.rpow_mul hbase, one_div_mul_cancel hs.ne', Real.rpow_one]

end HlawkaSchatten.AboveExponent
