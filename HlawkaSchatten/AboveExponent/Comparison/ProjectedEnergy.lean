/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Geometry.Projection
public import HlawkaSchatten.AboveExponent.Comparison.PairCoupling

/-! # Physical row curvature pays all six actual cyclic pair errors -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry

/-- Independent row shifts and the total shift combine through the original shared allocation. -/
theorem projected_physical_energy
    (x : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) (inputEnergy : Fin 3 → ℝ)
    {u d tau r a cd co D M cw totalEnergy : ℝ}
    (hd : d = tau*u) (htau : tau+2*r = 1)
    (hcd : 0 < cd) (hco : 0 < co) (hD : 0 < D) (hM : 0 < M) (hcw : 0 < cw)
    (hbound : 1/cd + tau^2/(2*co) ≤ D)
    (hMbound : (1+2*r)^2/D + M ≤ 2*co)
    (hinput : ∀ i : Fin 3, ∃ f : ℝ,
      let e := fun m => projectionInputError x n u d i m - f*projectionStar u d i m
      cd*(e i)^2 + co*((e (projectionNext i))^2+(e (projectionPrev i))^2) ≤ inputEnergy i)
    (htotal : ∃ gamma : ℝ,
      cw*(∑ m, (projectionTotalError x a m-gamma)^2) ≤ totalEnergy) :
    projectionCoefficient D M cw *
      (∑ i, ((projectionPairError x r i (projectionNext i))^2 +
        (projectionPairError x r i (projectionPrev i))^2)) ≤ (∑ i, inputEnergy i)+totalEnergy := by
  let E := projectionInputError x n u d
  let W := projectionTotalError x a
  let Z := projectionPairError x r
  let delta := fun i => projectionDiag tau (E i) i
  let skew := fun i => projectionSkew (E i) i
  have hrow (i : Fin 3) :
      ((delta i)^2+(1+2*r)^2*(skew i)^2)/D + M*(skew i)^2 ≤ inputEnergy i := by
    obtain ⟨f, hf⟩ := hinput i
    have hs := projection_shift hd (E i) i f
    have hc := projection_row_cauchy hcd hco hD hbound hMbound
      (fun m => E i m-f*projectionStar u d i m) i
    rw [hs.1, hs.2] at hc
    exact hc.trans hf
  have hrows := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hrows' : (∑ i, ((delta i)^2+(1+2*r)^2*(skew i)^2))/D +
      M*(∑ i, (skew i)^2) ≤ ∑ i, inputEnergy i := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hrows
    exact hrows
  obtain ⟨gamma, htotal⟩ := htotal
  have hsum (i : Fin 3) : Z i (projectionNext i)+Z i (projectionPrev i) =
      delta (projectionNext i)+(1+2*r)*skew (projectionNext i)+
        delta (projectionPrev i)-(1+2*r)*skew (projectionPrev i) :=
    (projection_pair_identities x n hd htau a i).1
  have hdiff (i : Fin 3) : Z i (projectionNext i)-Z i (projectionPrev i) =
      W (projectionNext i)-W (projectionPrev i)-2*skew i :=
    (projection_pair_identities x n hd htau a i).2
  have he := projection_energy_bound delta skew W Z (1+2*r) gamma hD hM hcw hsum hdiff
  exact he.trans (add_le_add hrows' htotal)

end HlawkaSchatten.AboveExponent
