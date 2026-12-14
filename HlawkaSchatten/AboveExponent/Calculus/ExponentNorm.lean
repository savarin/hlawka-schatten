/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.DiagonalConstruction.Basic
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Finite power norms as functions of the exponent

The arguments use finite moment inequalities and include zero coordinates
and the zero vector. No derivative at a coordinate axis is required.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

/-- The ordinary finite power norm decreases with its positive exponent. -/
theorem finitePowerNorm_antitone {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    AntitoneOn (fun p : ℝ => lpNorm p v) (Set.Ioi 0) := by
  classical
  intro p hp q _ hpq
  simpa only [lpNorm] using Real.rpow_sum_rpow_le
    (s := Finset.univ) (fun i _ => norm_nonneg (v i)) hp hpq

/-- The ordinary finite power norm is convex in its positive exponent. -/
theorem finitePowerNorm_convex {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun p : ℝ => lpNorm p v) := by
  classical
  have hordered {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      lpNorm (a * p + b * q) v ≤ a * lpNorm p v + b * lpNorm q v := by
    let r := a * p + b * q
    have hpr : p ≤ r := by
      calc
        p = a * p + b * p := by rw [← add_mul, hab, one_mul]
        _ ≤ r := add_le_add le_rfl (mul_le_mul_of_nonneg_left hpq hb)
    have hr : 0 < r := hp.trans_le hpr
    have ha1 : a ≤ 1 := by linarith only [hb, hab]
    have hba : b = 1 - a := by linarith only [hab]
    have hSp : 0 ≤ ∑ i, ‖v i‖ ^ p :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) p)
    have hSq : 0 ≤ ∑ i, ‖v i‖ ^ q :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) q)
    have hm := Real.lyapunov_inequality_of_nonneg
      (s := Finset.univ) (w := fun _ => (1 : ℝ)) (f := fun i => ‖v i‖)
      (by intro i hi; norm_num) (fun i _ => norm_nonneg (v i)) hp.le hq.le ha ha1
    simp only [one_mul, ← hba] at hm
    have hSr : 0 ≤ ∑ i, ‖v i‖ ^ r :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) r)
    have hroot := Real.rpow_le_rpow hSr hm (one_div_nonneg.mpr hr.le)
    have hpower (x : ℝ) (hx : 0 ≤ x) (u w : ℝ) (hu : u ≠ 0) :
        (x ^ w) ^ (1 / r) = (x ^ (1 / u)) ^ (w * u / r) := by
      rw [← Real.rpow_mul hx, ← Real.rpow_mul hx]
      congr 1
      field_simp [hu, hr.ne']
      <;> ring
    rw [Real.mul_rpow (Real.rpow_nonneg hSp a) (Real.rpow_nonneg hSq b),
      hpower _ hSp p a hp.ne', hpower _ hSq q b hq.ne'] at hroot
    change lpNorm r v ≤ lpNorm p v ^ (a * p / r) * lpNorm q v ^ (b * q / r) at hroot
    let A := a * p / r
    let B := b * q / r
    have hA : 0 ≤ A := div_nonneg (mul_nonneg ha hp.le) hr.le
    have hB : 0 ≤ B := div_nonneg (mul_nonneg hb hq.le) hr.le
    have hAB : A + B = 1 := by
      dsimp [A, B]
      rw [← add_div]
      exact div_self hr.ne'
    have hAa : A ≤ a := by
      apply (div_le_iff₀ hr).mpr
      exact mul_le_mul_of_nonneg_left hpr ha
    have hnorm : lpNorm q v ≤ lpNorm p v := finitePowerNorm_antitone v hp hq hpq
    have hgeom := Real.geom_mean_le_arith_mean2_weighted hA hB
      (lpNorm_nonneg p v) (lpNorm_nonneg q v) hAB
    have hlast : A * lpNorm p v + B * lpNorm q v ≤ a * lpNorm p v + b * lpNorm q v := by
      have hB' : B = 1 - A := by linarith only [hAB]
      have hm := mul_nonneg (sub_nonneg.mpr hAa) (sub_nonneg.mpr hnorm)
      rw [hB', hba]
      nlinarith only [hm]
    exact hroot.trans (hgeom.trans hlast)
  refine ⟨convex_Ioi _, ?_⟩
  intro p hp q hq a b ha hb hab
  change lpNorm (a * p + b * q) v ≤ a * lpNorm p v + b * lpNorm q v
  rcases le_total p q with hpq | hqp
  · exact hordered hp hq hpq ha hb hab
  · simpa only [add_comm] using hordered hq hp hqp hb ha (by linarith only [hab])

end HlawkaSchatten.AboveExponent
