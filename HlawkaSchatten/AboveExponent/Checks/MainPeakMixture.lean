/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakFunctional
public import HlawkaSchatten.AboveExponent.Calculus.WeightedDddFields
public import HlawkaSchatten.AboveExponent.Geometry.MainVertexWeights
/-! # Full original peak functional uses the SAME length/d/E mixture before pair interpolation -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def dddPeakScalar (n xyz d : Fin 3 → ℝ) (E : Fin 4 → ℝ)
    (t L beta : ℝ) (i : Fin 3) (j : Fin 4) (y : ℝ) : ℝ :=
  dddCoefficient n xyz L j i*y^t-(if j=0 then L else 2-L)*(t*d i+1/10)*y+
    E j*(if i=2 then beta*y^(1+t) else min 1 (y^(1+t)))
noncomputable def dddPeakFunctional (n xyz d : Fin 3 → ℝ) (E : Fin 4 → ℝ)
    (t L beta fee : ℝ) (y : Fin 3 → Fin 4 → ℝ) : ℝ :=
  fee+∑ i : Fin 3,(2*(t*d i+1/10)+∑ j : Fin 4,dddPeakScalar n xyz d E t L beta i j (y i j))

/-- All original capped and plain values are retained in the real full expression. -/
theorem Checks.MainPeak.PeakParameters.functional_eq_ddd (P : Checks.MainPeak.PeakParameters)
    (t L beta fee : ℝ) (y : ℕ → ℕ → ℝ) :
    P.functional t L beta fee y=dddPeakFunctional (fun j => (P.point j:ℝ))
      (fun i => (P.xyz i:ℝ)) (fun i => (P.d i:ℝ)) (fun j => (P.e j:ℝ))
      t L beta fee (fun i j => y i.val j.val) := by rfl

/-- Each original capped/capped/plain scalar is affine in the SAME length and multiplier data. -/
theorem weighted_ddd_peak_scalar {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n d : ι → Fin 3 → ℝ) (E : ι → Fin 4 → ℝ) (bar xyz : Fin 3 → ℝ) (t L beta : ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j)
    (i : Fin 3) (j : Fin 4) (y : ℝ) :
    (∑ v,w v*dddPeakScalar (n v) xyz (d v) (E v) t L beta i j y)=
      dddPeakScalar bar xyz (fun i => ∑ v,w v*d v i) (fun j => ∑ v,w v*E v j) t L beta i j y := by
  have hc := weighted_ddd_coefficient w n bar xyz L hw hn j i
  have hd : (∑ v,w v*(t*d v i+1/10))=t*(∑ v,w v*d v i)+1/10 := by
    simp only [mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hw,one_mul,Finset.mul_sum]
    apply congrArg (fun z : ℝ => z+1/10)
    apply Finset.sum_congr rfl
    intro v _
    ring
  dsimp only [dddPeakScalar]
  calc
    _ = (∑ v,w v*dddCoefficient (n v) xyz L j i)*y^t-
        (if j=0 then L else 2-L)*(∑ v,w v*(t*d v i+1/10))*y+
        (∑ v,w v*E v j)*(if i=2 then beta*y^(1+t) else min 1 (y^(1+t))) := by
      simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by rw [hc,hd]

/-- The full original peak score, all12children and ALL three distinct multipliers use the SAME weights. -/
theorem weighted_ddd_peak_functional {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n d : ι → Fin 3 → ℝ) (E : ι → Fin 4 → ℝ) (bar xyz : Fin 3 → ℝ)
    (fee : ι → ℝ) (t L beta : ℝ) (y : Fin 3 → Fin 4 → ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j) :
    (∑ v,w v*dddPeakFunctional (n v) xyz (d v) (E v) t L beta (fee v) y)=
      dddPeakFunctional bar xyz (fun i => ∑ v,w v*d v i) (fun j => ∑ v,w v*E v j)
        t L beta (∑ v,w v*fee v) y := by
  have hd (i : Fin 3) : (∑ v,w v*(2*(t*d v i+1/10)))=2*(t*(∑ v,w v*d v i)+1/10) := by
    calc
      _ = 2*t*(∑ v,w v*d v i)+(2/10)*(∑ v,w v) := by
        simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [hw];ring
  have hsum {κ : Type} [Fintype κ] (A : ι → ℝ) (B : ι → κ → ℝ) :
      (∑ v,w v*(A v+∑ j,B v j))=(∑ v,w v*A v)+∑ j,∑ v,w v*B v j := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hi (i : Fin 3) :
      (∑ v,w v*(2*(t*d v i+1/10)+∑ j : Fin 4,dddPeakScalar (n v) xyz (d v) (E v) t L beta i j (y i j)))=
      2*(t*(∑ v,w v*d v i)+1/10)+∑ j : Fin 4,
        dddPeakScalar bar xyz (fun i => ∑ v,w v*d v i) (fun j => ∑ v,w v*E v j) t L beta i j (y i j) := by
    rw [hsum (fun v => 2*(t*d v i+1/10))
      (fun v (j : Fin 4) => dddPeakScalar (n v) xyz (d v) (E v) t L beta i j (y i j)),hd]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact weighted_ddd_peak_scalar w n d E bar xyz t L beta hw hn i j (y i j)
  change (∑ v,w v*(fee v+∑ i : Fin 3,_))=(∑ v,w v*fee v)+∑ i : Fin 3,_
  rw [hsum fee (fun v (i : Fin 3) => 2*(t*d v i+1/10)+∑ j : Fin 4,
    dddPeakScalar (n v) xyz (d v) (E v) t L beta i j (y i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact hi i

/-- All four original target bonuses and all own lengths use the SAME reconstruction. -/
theorem weighted_ddd_peak_target {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n : ι → Fin 3 → ℝ) (E : ι → Fin 4 → ℝ) (bar : Fin 3 → ℝ) (L : ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j) :
    (∑ v,w v*((2-L)*(∑ j,n v j)+L+(∑ j,E v j)))=
      (2-L)*(∑ j,bar j)+L+(∑ j,∑ v,w v*E v j) := by
  have hs : (∑ v,w v*(∑ j,n v j))=∑ j,bar j := by
    simpa only [one_mul] using weighted_linear_form_exact w n bar hn (fun _ => 1)
  have he : (∑ v,w v*(∑ j,E v j))=∑ j,∑ v,w v*E v j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have h := original_vertex_target_mix w (fun v => ∑ j,n v j) (fun v => ∑ j,E v j) L hw
  rwa [hs,he] at h

end HlawkaSchatten.AboveExponent
