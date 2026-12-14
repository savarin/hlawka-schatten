/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Calculus.ExponentEntropy
public import HlawkaSchatten.AboveExponent.Calculus.ExponentNorm
public import HlawkaSchatten.AboveExponent.Calculus.EntropyMatchedDefect
public import HlawkaSchatten.AboveExponent.Foundation.Threshold
public import Mathlib.Analysis.MeanInequalities

/-!
# Fixed-input foundations for exponent drift

All seven norm terms vary at their own exponent. No normalization is
transported to a different exponent, and zero vectors remain included.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def classicalPowerDefect (p : ℝ) (x : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (∑ i, lpNorm p (x i)) + lpNorm p (stationarityTotal x) -
    ∑ i, lpNorm p (stationarityPair x i)

/-- The dimension-three norm comparison includes equality and every zero coordinate. -/
theorem finitePowerNorm_compare_three {u p : ℝ} (hu : 0 < u) (hup : u ≤ p)
    (x : Fin 3 → ℝ) :
    lpNorm u x ≤ Real.exp (Real.log 3 * (1 / u - 1 / p)) * lpNorm p x := by
  classical
  have hp : 0 < p := hu.trans_le hup
  let Q : ℝ := ∑ i, ‖x i‖ ^ u
  let R : ℝ := ∑ i, ‖x i‖ ^ p
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hpow (i : Fin 3) : (‖x i‖ ^ u) ^ (p / u) = ‖x i‖ ^ p := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    field_simp [hu.ne']
  have hm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun i : Fin 3 => ‖x i‖ ^ u)
    ((one_le_div hu).mpr hup) (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  simp_rw [hpow] at hm
  norm_num only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hm
  change Q ^ (p / u) ≤ (3 : ℝ) ^ (p / u - 1) * R at hm
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hQ (p / u)) hm
    (one_div_nonneg.mpr hp.le)
  rw [← Real.rpow_mul hQ,
    Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _) hR,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hr
  have heL : (p / u) * (1 / p) = 1 / u := by field_simp [hu.ne', hp.ne']
  have heR : (p / u - 1) * (1 / p) = 1 / u - 1 / p := by
    field_simp [hu.ne', hp.ne']
    <;> ring
  rw [heL, heR, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)] at hr
  exact hr

/-- The ordinary defect derivative is at fixed vectors, including all zero-vector cases. -/
theorem classicalPowerDefect_hasDerivAt_exponent {p : ℝ} (hp : 0 < p)
    (x : Fin 3 → Fin 3 → ℝ) :
    HasDerivAt (fun u : ℝ => classicalPowerDefect u x)
      (-(((∑ i, centeredEntropyNorm p (x i)) + centeredEntropyNorm p (stationarityTotal x) -
        ∑ i, centeredEntropyNorm p (stationarityPair x i)) +
          (11 / 20 : ℝ) * classicalPowerDefect p x) / p ^ 2) p := by
  have hs := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    finitePowerNorm_hasDerivAt_exponent hp (x i))
  have ht := finitePowerNorm_hasDerivAt_exponent hp (stationarityTotal x)
  have hpairs := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    finitePowerNorm_hasDerivAt_exponent hp (stationarityPair x i))
  have h := (hs.add ht).sub hpairs
  convert! h using 1
  simp only [centeredEntropyNorm, classicalPowerDefect, Fin.sum_univ_three]
  ring

private theorem classicalPowerDefect_cost (p : ℝ) (x : Fin 3 → Fin 3 → ℝ) :
    classicalPowerDefect p x = inputSizeSum (lpNorm p) (x 0) (x 1) (x 2) +
      lpNorm p (stationarityTotal x) - pairSizeSum (lpNorm p) (x 0) (x 1) (x 2) := by
  have h0 : stationarityPair x 0 = x 1 + x 2 := by
    ext i
    simp only [stationarityPair, stationarityTotal, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply]
    ring
  have h1 : stationarityPair x 1 = x 0 + x 2 := by
    ext i
    simp only [stationarityPair, stationarityTotal, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply]
    ring
  have h2 : stationarityPair x 2 = x 0 + x 1 := by
    ext i
    simp only [stationarityPair, stationarityTotal, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply]
    ring
  simp only [classicalPowerDefect, Fin.sum_univ_three, h0, h1, h2, inputSizeSum, pairSizeSum]
  ring

/-- The registered closed critical endpoint is the initial sign for the actual defect. -/
theorem classicalPowerDefect_at_critical (x : Fin 3 → Fin 3 → ℝ) :
    0 ≤ classicalPowerDefect criticalExponent x := by
  have h := hlawka_at_criticalExponent 3 (x 0) (x 1) (x 2)
  rw [tripleGap_eq_cost, pairGapSum_eq_cost] at h
  have ht : stationarityTotal x = x 0 + x 1 + x 2 := by
    simp only [stationarityTotal, Fin.sum_univ_three]
  rw [classicalPowerDefect_cost, ht]
  nlinarith only [h]

/-- Actual sharp equality fixes the final defect with its negative sign. -/
theorem SharpTriple.classicalPowerDefect_eq {p : ℝ} (x : SharpTriple p) :
    classicalPowerDefect p x.inputs = -(1 - sharpReciprocal p) *
      (inputSizeSum (lpNorm p) (x.inputs 0) (x.inputs 1) (x.inputs 2) - 1) := by
  rw [classicalPowerDefect_cost, x.cost_eq, x.total_one]
  ring

end HlawkaSchatten.AboveExponent
