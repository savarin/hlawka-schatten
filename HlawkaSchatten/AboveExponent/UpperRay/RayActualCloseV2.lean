module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnActualLocalization
public import HlawkaSchatten.AboveExponent.UpperRay.MemberCurvatureActualV2
public import HlawkaSchatten.AboveExponent.UpperRay.TotalCurvatureActualV2
public import HlawkaSchatten.AboveExponent.UpperRay.PairCurvatureActualV3
public import HlawkaSchatten.AboveExponent.UpperRay.RayCyclicAdapter

/-! Original upper ray: actual localization, literal Q7 curvature and the proved weighted Q1 close. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set

theorem ray_actual_curvature_bounds {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p)
    (X : SharpTriple p) (hw : ∀ m, (6 / 25 : ℝ) ≤ stationarityTotal X.inputs m)
    (hdiag : ∀ m, X.inputUnit m m ≤ 0)
    (hfloor : ∀ i m, i ≠ m → (5 / 8 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) ≤ X.inputUnit i m)
    (hhead : ∀ m, (116 / 125 : ℝ) ≤ X.pairUnit m m)
    (hg : ∀ i m, i ≠ m → -(11 / 25 : ℝ) ≤ X.pairUnit i m)
    (hoff : ∀ i m, i ≠ m → |X.pairUnit i m| ≤ (69 / 100 : ℝ))
    (htheta : ∀ m, -X.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal X.inputs m)
    (hH : ∀ i m, i ≠ m → (2 - sharpReciprocal p) * (X.inputUnit i m) ^ (p - 1) ≤ 1) :
    let u := 1 / cyclicA p tau
    let a := (3 : ℝ) ^ (-(1 / p))
    let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
    let W := projectionTotalError X.inputs a
    let gamma := (W 0 + W 1 + W 2) / 3
    ∃ k : Fin 3 → ℝ, RayCurvatureBounds p (1 / cyclicConstant p) F X (cyclicReference p tau)
      u (tau * u) ((1 - tau) / 2) a gamma k := by
  classical
  let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
  let a := (3 : ℝ) ^ (-(1 / p))
  let W := projectionTotalError X.inputs a
  let gamma := (W 0 + W 1 + W 2) / 3
  have hw0 (m : Fin 3) : 0 < stationarityTotal X.inputs m := by linarith only [hw m]
  have hpair (i : Fin 3) := pair_actual_normSupport_curvature hp ht hmax X hw0 hdiag hfloor
    hhead hg hoff htheta hH i
  let k := fun i : Fin 3 => Classical.choose (hpair i)
  have hk (i : Fin 3) := Classical.choose_spec (hpair i)
  refine ⟨k, ?_⟩
  refine { weight_nonneg := fun i => (hk i).1
           weight_cap := fun i => (hk i).2.1.le
           weight_budget := fun i => (hk i).2.2.1.le
           input_bound := ?_
           total_bound := ?_
           pair_bound := fun i => (hk i).2.2.2 }
  · intro i
    have h := member_actual_normSupport_curvature hp ht hmax X i (hdiag i)
      (fun m hm => hfloor i m (Ne.symm hm))
    simpa only [one_div, div_eq_mul_inv, one_mul] using h
  · have hi := cyclic_maximizer_interval hp ht hmax
    exact total_actual_normSupport_curvature hp ⟨by linarith only [hi.1], hi.2⟩ X hw

theorem ray_actual_reciprocal_lower {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    1 / cyclicConstant p ≤ sharpReciprocal p := by
  obtain ⟨X⟩ := sharp_upper_ray_nonempty hp
  obtain ⟨_e, _sgn, Y, _hs, _hi, _hn, _hP, _hW, hw, hd, hu, hb, hg, _hrho, hoff, ht, hH⟩ :=
    column_exists_localized_frame hp X
  obtain ⟨tau, htau, hmax, hcost, hslope⟩ := cyclic_upper_ray_reference_exists hp
  have hti : tau ∈ Icc (1 / 2 : ℝ) 2 := ⟨by linarith only [htau.1], by linarith only [htau.2]⟩
  obtain ⟨k, hc⟩ := ray_actual_curvature_bounds hp hti hmax Y (fun m => (hw m).le)
    (fun m => (hd m).le) (fun i m him => (hu i m him).le) (fun m => (hb m).le)
    hg (fun i m him => (hoff i m him).le) ht hH
  exact ray_reciprocal_lower_of_curvature hp Y k htau.1.le htau.2
    (curvature_scale_bounds hp).1 hcost hslope hc

theorem ray_actual_hlawka {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    {ι : Type*} [Fintype ι] : HasHlawkaConstant (lpNorm p : (ι → ℝ) → ℝ) (cyclicConstant p) := by
  exact cyclic_hlawka_of_reciprocal_lower (upper_ray_above_critical hp) (ray_actual_reciprocal_lower hp)

end HlawkaSchatten.AboveExponent.UpperRay
