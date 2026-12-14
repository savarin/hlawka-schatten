/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Cyclic.Tangency
public import HlawkaSchatten.AboveExponent.Cyclic.CostCalculus

/-!
# A stationary cyclic jet supplies the tangent identities

The norm-line and Euler argument generalizes Cyclic.Tangency. The exact
zero cost and zero slope are explicit conditional inputs, with no global
cyclic extremum or Hlawka assumption. Their producer is separate.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set Filter
open scoped Topology

private noncomputable def cyclicResidual (p ell t : ℝ) : ℝ :=
  (2 - ell) * (3 * lpNorm p (cyclicX t)) +
    ell * lpNorm p (cyclicX t + cyclicY t + cyclicZ t) -
      3 * lpNorm p (cyclicX t + cyclicY t)

private theorem norm_line_gradient {p : ℝ} (hp : 2 < p)
    (v h : Fin 3 → ℝ) (hv : 0 < lpNorm p v) :
    HasDerivAt (fun t : ℝ => lpNorm p (v + t • h))
      (∑ i, powerGradient p (v i / lpNorm p v) * h i) 0 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hvne : v ≠ 0 := by
    intro hz
    rw [hz, lpNorm_zero hp0] at hv
    exact (lt_irrefl 0) hv
  have hd := hasDerivAt_lpNorm_line hp1 v h 0 (by simpa using hvne)
  simpa only [zero_smul, add_zero, normSlope_eq_unitGradient hp v h hv] using hd

private theorem unit_gradient_euler {p : ℝ} (hp : 2 < p)
    (v : Fin 3 → ℝ) (hv : 0 < lpNorm p v) :
    (∑ i, powerGradient p (v i / lpNorm p v) * v i) = lpNorm p v := by
  have hp0 : 0 < p := by linarith
  have hpair : powerPair p v v = powerSum p v := by
    unfold powerPair powerSum
    apply Finset.sum_congr rfl
    intro i _
    change powerGradient p (v i) * v i = |v i| ^ p
    rw [powerGradient_mul_self hp0]
    unfold powerPotential
    field_simp [hp0.ne']
  rw [← normSlope_eq_unitGradient hp v v hv]
  unfold normSlope
  rw [powerSum_root_pred hp0, hpair, powerSum_eq_lpNorm_rpow hp0]
  have hpow : lpNorm p v ^ p = lpNorm p v ^ (p - 1) * lpNorm p v := by
    calc
      lpNorm p v ^ p = lpNorm p v ^ ((p - 1) + 1) := by congr 1; ring
      _ = lpNorm p v ^ (p - 1) * lpNorm p v := by
        rw [Real.rpow_add hv, Real.rpow_one]
  rw [hpow]
  simp [(Real.rpow_pos_of_pos hv (p - 1)).ne']


theorem cyclic_tangent_identities_of_jet {p tau : ℝ} (hp : 2 < p) (ell : ℝ)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1)
    (hcost : cyclicCostPerInput p ell tau = 0)
    (hslope : cyclicCostSlope p ell tau = 0) :
    let a := 1 / (3 : ℝ) ^ (1 / p)
    let u := 1 / cyclicA p tau
    let d := tau * u
    let r := (1 - tau) / 2
    let C := 2 / cyclicB p tau
    ((2 - ell) * powerGradient p (-d) + ell * powerGradient p a =
      2 * powerGradient p (r * C)) ∧
    ((2 - ell) * powerGradient p u + ell * powerGradient p a =
      powerGradient p C + powerGradient p (r * C)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have ht0 : 0 ≤ tau := by linarith [ht.1]
  have htwo : 0 < 2 - tau := by linarith [ht.2]
  let a := 1 / (3 : ℝ) ^ (1 / p)
  let u := 1 / cyclicA p tau
  let d := tau * u
  let r := (1 - tau) / 2
  let C := 2 / cyclicB p tau
  change ((2 - ell) * powerGradient p (-d) + ell * powerGradient p a =
    2 * powerGradient p (r * C)) ∧
    ((2 - ell) * powerGradient p u + ell * powerGradient p a =
      powerGradient p C + powerGradient p (r * C))
  let vx := cyclicX tau
  let vp := cyclicX tau + cyclicY tau
  let vt := cyclicX tau + cyclicY tau + cyclicZ tau
  have hnx : lpNorm p vx = cyclicA p tau := lpNorm_cyclicX ht0
  have hnp : lpNorm p vp = cyclicB p tau := lpNorm_cyclicXY p tau
  have hnt : lpNorm p vt = (3 : ℝ) ^ (1 / p) * (2 - tau) := by
    simpa only [abs_of_pos htwo] using lpNorm_cyclicXYZ hp0 tau
  have hxpos : 0 < lpNorm p vx := by rw [hnx]; exact cyclicA_pos ht0
  have hpvec : vp = ![1 - tau, 1 - tau, 2] := by
    ext i
    fin_cases i <;> simp [vp, cyclicX, cyclicY] <;> ring
  have hpne : vp ≠ 0 := by
    intro h
    have h2 := congrFun h 2
    rw [hpvec] at h2
    norm_num at h2
  have hppos : 0 < lpNorm p vp := lpNorm_pos hp0 hpne
  have htvec : vt = fun _ => 2 - tau := by
    ext i
    fin_cases i <;> simp [vt, cyclicX, cyclicY, cyclicZ] <;> ring
  have htpos : 0 < lpNorm p vt := by rw [hnt]; positivity
  let jd := powerGradient p (-tau / cyclicA p tau)
  let ju := powerGradient p (1 / cyclicA p tau)
  let jo := powerGradient p ((1 - tau) / cyclicB p tau)
  let jc := powerGradient p (2 / cyclicB p tau)
  let ja := powerGradient p ((2 - tau) / lpNorm p vt)
  have hdx : HasDerivAt (fun s : ℝ => lpNorm p (cyclicX (tau + s))) (-jd) 0 := by
    have h := norm_line_gradient hp vx (![-1, 0, 0] : Fin 3 → ℝ) hxpos
    rw [hnx] at h
    convert h using 1
    · funext s
      congr 1
      ext i
      fin_cases i <;> simp [vx, cyclicX]
      ring
    · simp [jd, vx, cyclicX, Fin.sum_univ_three]
  have hdp : HasDerivAt (fun s : ℝ => lpNorm p (cyclicX (tau + s) + cyclicY (tau + s)))
      (-2 * jo) 0 := by
    have h := norm_line_gradient hp vp (![-1, -1, 0] : Fin 3 → ℝ) hppos
    rw [hnp] at h
    convert h using 1
    · funext s
      congr 1
      ext i
      fin_cases i <;> simp [vp, cyclicX, cyclicY] <;> ring
    · simp [jo, hpvec, Fin.sum_univ_three]
      ring
  have hdt : HasDerivAt (fun s : ℝ => lpNorm p
      (cyclicX (tau + s) + cyclicY (tau + s) + cyclicZ (tau + s))) (-3 * ja) 0 := by
    have h := norm_line_gradient hp vt (fun _ : Fin 3 => (-1 : ℝ)) htpos
    convert h using 1
    · funext s
      congr 1
      ext i
      fin_cases i <;> simp [vt, cyclicX, cyclicY, cyclicZ] <;> ring
    · simp [ja, htvec]
  have hf : HasDerivAt (fun s : ℝ => cyclicResidual p ell (tau + s))
      (-3 * ((2 - ell) * jd + ell * ja - 2 * jo)) 0 := by
    convert ((hdx.const_mul (3 * (2 - ell))).add (hdt.const_mul ell)).sub
      (hdp.const_mul 3) using 1
    · funext s
      dsimp only [cyclicResidual, Pi.add_apply, Pi.sub_apply]
      ring
    · ring
  have hfzero : cyclicResidual p ell tau = 0 := by
    have heq : cyclicResidual p ell tau = 3 * cyclicCostPerInput p ell tau := by
      unfold cyclicResidual cyclicCostPerInput
      rw [lpNorm_cyclicX ht0, lpNorm_cyclicXYZ hp0, lpNorm_cyclicXY,
        abs_of_pos htwo]
      ring
    rw [heq, hcost, mul_zero]
  have hpath : Tendsto (fun s : ℝ => tau + s) (𝓝 0) (𝓝 tau) := by
    have hh : ContinuousAt (fun s : ℝ => tau + s) 0 :=
      continuousAt_const.add continuousAt_id
    simpa only [add_zero] using hh.tendsto
  have hmem : ∀ᶠ s : ℝ in 𝓝 0, tau + s ∈ Icc (1 / 2 : ℝ) 2 :=
    hpath.eventually (Icc_mem_nhds ht.1 (by linarith [ht.2]))
  have hjet : HasDerivAt (fun s : ℝ => cyclicCostPerInput p ell (tau + s))
      (cyclicCostSlope p ell tau) 0 := by
    have hd := (hasDerivAt_cyclicCostPerInput hp ell (t := tau + 0)
      (by linarith [ht.1])).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add tau)
    simpa only [add_zero, Function.comp_def, id_eq, mul_one] using hd
  have hreplace : (fun s : ℝ => cyclicResidual p ell (tau + s)) =ᶠ[𝓝 0]
      (fun s : ℝ => 3 * cyclicCostPerInput p ell (tau + s)) := by
    filter_upwards [hmem] with s hs
    unfold cyclicResidual cyclicCostPerInput
    rw [lpNorm_cyclicX (by linarith [hs.1]), lpNorm_cyclicXYZ hp0,
      lpNorm_cyclicXY, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    ring
  have hzeroD : HasDerivAt (fun s : ℝ => cyclicResidual p ell (tau + s)) 0 0 := by
    have hd := (hjet.const_mul 3).congr_of_eventuallyEq hreplace
    simpa only [hslope, mul_zero] using hd
  have hd0 := hzeroD.unique hf
  have hdiag : (2 - ell) * jd + ell * ja - 2 * jo = 0 := by linarith
  have ex : -tau * jd + 2 * ju = cyclicA p tau := by
    have h := unit_gradient_euler hp vx hxpos
    rw [hnx] at h
    simp [vx, cyclicX, jd, ju, Fin.sum_univ_three] at h ⊢
    nlinarith only [h]
  have ep : 2 * (1 - tau) * jo + 2 * jc = cyclicB p tau := by
    have h := unit_gradient_euler hp vp hppos
    rw [hnp] at h
    simp [hpvec, jo, jc, Fin.sum_univ_three] at h ⊢
    nlinarith only [h]
  have et : 3 * (2 - tau) * ja = lpNorm p vt := by
    have h := unit_gradient_euler hp vt htpos
    simpa [htvec, ja, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using h
  have hc : (2 - ell) * (3 * (-tau * jd + 2 * ju)) +
      ell * (3 * (2 - tau) * ja) - 3 * (2 * (1 - tau) * jo + 2 * jc) = 0 := by
    rw [ex, ep, et]
    have hh := hfzero
    change (2 - ell) * (3 * lpNorm p vx) + ell * lpNorm p vt -
      3 * lpNorm p vp = 0 at hh
    simpa only [hnx, hnp] using hh
  have hoff : (2 - ell) * ju + ell * ja - jc - jo = 0 := by
    linear_combination (1 / 6 : ℝ) * hc + (tau / 2) * hdiag
  have hja : ja = powerGradient p a := by
    dsimp [ja, a]
    congr 1
    rw [hnt]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 / p)).ne', htwo.ne']
  have hjd : jd = powerGradient p (-d) := by
    dsimp [jd, d, u]
    congr 1
    ring
  have hjo : jo = powerGradient p (r * C) := by
    dsimp [jo, r, C]
    congr 1
    field_simp [(hnp ▸ hppos).ne']
  have hjc : jc = powerGradient p C := rfl
  constructor
  · rw [← hjd, ← hja, ← hjo]
    linarith only [hdiag]
  · change (2 - ell) * ju + ell * powerGradient p a = powerGradient p C + powerGradient p (r * C)
    rw [← hja, ← hjc, ← hjo]
    linarith only [hoff]

end HlawkaSchatten.AboveExponent
