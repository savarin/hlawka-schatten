/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.EntropyValues
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The norm derivative as the exponent varies

The vector remains fixed. Zero coordinates are treated by local constancy
of their power term; the zero vector has its own included derivative case.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Filter
open scoped Topology

private theorem exponentPower_hasDerivAt {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) :
    HasDerivAt (fun u : ℝ => a ^ u) (a ^ p * Real.log a) p := by
  rcases eq_or_lt_of_le ha with ha | ha
  · rw [← ha]
    have he : (fun u : ℝ => (0 : ℝ) ^ u) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_gt_nhds hp] with u hu
      exact Real.zero_rpow hu.ne'
    simpa only [Real.zero_rpow hp.ne', zero_mul] using
      (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq he
  · convert! (hasDerivAt_id p).const_rpow ha using 1
    simp only [id_eq, mul_one]
    ring

/-- The exponent derivative includes all zero-coordinate and zero-vector cases. -/
theorem finitePowerNorm_hasDerivAt_exponent {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ) :
    HasDerivAt (fun u : ℝ => lpNorm u x)
      (-lpNorm p x * threeEntropy (normalizedPowerMass p x) / p ^ 2) p := by
  by_cases hx : x = 0
  · subst x
    have he : (fun u : ℝ => lpNorm u (0 : Fin 3 → ℝ)) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_gt_nhds hp] with u hu
      exact lpNorm_zero hu
    simpa only [lpNorm_zero hp, neg_zero, zero_mul, zero_div] using
      (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq he
  let Q (u : ℝ) := ∑ i, |x i| ^ u
  let T := ∑ i, |x i| ^ p * Real.log |x i|
  have hNpos : 0 < lpNorm p x := lpNorm_pos hp hx
  have hNpow : lpNorm p x ^ p = Q p := by
    simpa only [Q, Real.norm_eq_abs] using lpNorm_rpow hp x
  have hQpos : 0 < Q p := by
    rw [← hNpow]
    exact Real.rpow_pos_of_pos hNpos p
  have hm (i : Fin 3) : normalizedPowerMass p x i = |x i| ^ p / Q p := by
    dsimp only [normalizedPowerMass]
    rw [abs_div, abs_of_pos hNpos, Real.div_rpow (abs_nonneg _) hNpos.le p, hNpow]
  have hHatom (i : Fin 3) : Real.negMulLog (normalizedPowerMass p x i) =
      (|x i| ^ p * Real.log (Q p) - p * (|x i| ^ p * Real.log |x i|)) / Q p := by
    rw [hm]
    by_cases hi : |x i| = 0
    · simp only [hi, Real.zero_rpow hp.ne', zero_div, Real.negMulLog_zero,
        zero_mul, mul_zero, sub_self]
    have hapos : 0 < |x i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hi)
    have hap : 0 < |x i| ^ p := Real.rpow_pos_of_pos hapos p
    rw [Real.negMulLog, Real.log_div hap.ne' hQpos.ne', Real.log_rpow hapos p]
    ring
  have hH : threeEntropy (normalizedPowerMass p x) = Real.log (Q p) - p * T / Q p := by
    unfold threeEntropy
    simp_rw [hHatom]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    change (Q p * Real.log (Q p) - p * T) / Q p = _
    field_simp [hQpos.ne']
  have hQ : HasDerivAt Q T p := by
    dsimp only [Q, T]
    exact HasDerivAt.fun_sum (fun i _ => exponentPower_hasDerivAt hp (abs_nonneg (x i)))
  have hInv : HasDerivAt (fun u : ℝ => 1 / u) (-1 / p ^ 2) p := by
    convert! (hasDerivAt_id p).inv hp.ne' using 1 <;> simp only [one_div]
    funext u
    rfl
  have hraw := hQ.rpow hInv hQpos
  have hroot : Q p ^ (1 / p) = lpNorm p x := by
    simp only [lpNorm, Q, Real.norm_eq_abs]
  have hd : T * (1 / p) * Q p ^ (1 / p - 1) +
      (-1 / p ^ 2) * Q p ^ (1 / p) * Real.log (Q p) =
      -lpNorm p x * threeEntropy (normalizedPowerMass p x) / p ^ 2 := by
    rw [Real.rpow_sub hQpos, Real.rpow_one, hroot, hH]
    field_simp [hp.ne', hQpos.ne']
    ring
  rw [hd] at hraw
  simpa only [lpNorm, Q, Real.norm_eq_abs] using hraw

end HlawkaSchatten.AboveExponent
