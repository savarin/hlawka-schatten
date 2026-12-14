/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Reduction.SharpData
public import HlawkaSchatten.AboveExponent.Calculus.SignedPower
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Three-point entropy and centered norm values

Zero atoms and coordinates are retained. The sole nonzero-vector
hypothesis is on probability normalization, not the final value estimate.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def threeEntropy (r : Fin 3 → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (r i)
noncomputable def normalizedPowerMass (p : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => |x i / lpNorm p x| ^ p
noncomputable def centeredEntropyNorm (p : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  lpNorm p x * (threeEntropy (normalizedPowerMass p x) - 11 / 20)
noncomputable def entropyGradientScore (p : ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => -Real.log (r i) - threeEntropy r + (threeEntropy r - 11 / 20) / p
noncomputable def centeredEntropyGradient (p : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => p * powerGradient p (x i / lpNorm p x) *
    entropyGradientScore p (normalizedPowerMass p x) i

/-- Normalized masses form a probability vector, including zero coordinates. -/
theorem normalizedPowerMass_probability {p : ℝ} (hp : 0 < p) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    (∀ i, 0 ≤ normalizedPowerMass p x i) ∧ ∑ i, normalizedPowerMass p x i = 1 := by
  have hN : 0 < lpNorm p x := lpNorm_pos hp hx
  have hNp : 0 < lpNorm p x ^ p := Real.rpow_pos_of_pos hN p
  have hsum : lpNorm p x ^ p = ∑ i, |x i| ^ p := by
    simpa only [Real.norm_eq_abs] using lpNorm_rpow hp x
  constructor
  · intro i
    exact Real.rpow_nonneg (abs_nonneg _) p
  · calc
      ∑ i, normalizedPowerMass p x i = ∑ i, |x i| ^ p / lpNorm p x ^ p := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [normalizedPowerMass]
        rw [abs_div, abs_of_pos hN, Real.div_rpow (abs_nonneg _) hN.le p]
      _ = (∑ i, |x i| ^ p) / lpNorm p x ^ p := by rw [Finset.sum_div]
      _ = 1 := by rw [← hsum, div_self hNp.ne']

/-- The closed simplex entropy bounds include every face and vertex. -/
theorem threeEntropy_bounds (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) :
    0 ≤ threeEntropy r ∧ threeEntropy r ≤ Real.log 3 := by
  have hi1 (i : Fin 3) : r i ≤ 1 := by
    calc
      r i ≤ ∑ j, r j := Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
      _ = 1 := hs
  have hpoint (i : Fin 3) : Real.negMulLog (r i) ≤
      r i * Real.log 3 + 1 / 3 - r i := by
    rcases eq_or_lt_of_le (hr i) with hi | hi
    · rw [← hi]
      norm_num
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr
        (mul_pos (by norm_num : (0 : ℝ) < 3) hi))
      have he : Real.log ((3 * r i)⁻¹) = -Real.log 3 - Real.log (r i) := by
        rw [Real.log_inv, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hi.ne']
        ring
      rw [he] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog hi.le
      have hc : r i * ((3 * r i)⁻¹ - 1) = 1 / 3 - r i := by
        field_simp [hi.ne']
      rw [hc] at hm
      dsimp only [Real.negMulLog]
      nlinarith only [hm]
  constructor
  · exact Finset.sum_nonneg (fun i _ => Real.negMulLog_nonneg (hr i) (hi1 i))
  · calc
      threeEntropy r ≤ ∑ i, (r i * Real.log 3 + 1 / 3 - r i) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = Real.log 3 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hs]
        norm_num

/-- The centered norm function has its stated value at the zero vector. -/
theorem centeredEntropyNorm_zero {p : ℝ} (hp : 0 < p) :
    centeredEntropyNorm p (0 : Fin 3 → ℝ) = 0 := by
  simp only [centeredEntropyNorm, lpNorm_zero hp, zero_mul]

/-- The value bound retains every vector and every positive exponent. -/
theorem centeredEntropyNorm_abs_le {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ) :
    |centeredEntropyNorm p x| ≤ (11 / 20 : ℝ) * lpNorm p x := by
  by_cases hx : x = 0
  · subst x
    rw [centeredEntropyNorm_zero hp, abs_zero, lpNorm_zero hp, mul_zero]
  obtain ⟨hr, hs⟩ := normalizedPowerMass_probability hp hx
  obtain ⟨hH0, hH1⟩ := threeEntropy_bounds (normalizedPowerMass p x) hr hs
  have hc : |threeEntropy (normalizedPowerMass p x) - 11 / 20| ≤ (11 / 20 : ℝ) := by
    apply abs_le.mpr
    constructor
    · linarith only [hH0]
    · linarith only [hH1, Real.log_three_lt_d9]
  rw [centeredEntropyNorm, abs_mul, abs_of_nonneg (lpNorm_nonneg p x)]
  calc
    _ ≤ lpNorm p x * (11 / 20 : ℝ) := mul_le_mul_of_nonneg_left hc (lpNorm_nonneg p x)
    _ = (11 / 20 : ℝ) * lpNorm p x := mul_comm _ _

end HlawkaSchatten.AboveExponent
