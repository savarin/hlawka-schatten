/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakArgumentDomains
public import HlawkaSchatten.AboveExponent.Checks.MainPeakMixture
/-! # Complete strict original peak support after the SAME length/d/E reconstruction -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent Checks.MainLow Checks.MainFloor Checks.Support

theorem PeakParameters.target_cast (P : PeakParameters) (k : Fin 5) :
    ((P.expectedSignature k).target:ℝ)=(2-(curveKnotL k:ℝ))*(∑ j : Fin 3,(P.point j:ℝ))+
      (curveKnotL k:ℝ)+(∑ j : Fin 4,(P.e j:ℝ)) := by
  norm_num [PeakParameters.expectedSignature,Fin.sum_univ_three,Fin.sum_univ_four,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul]

theorem PeakParameters.fee_cast (P : PeakParameters) (k : Fin 5) :
    (P.fee k:ℝ)=(mainKnotFee curveKnotL k:ℝ)*
      dddFeeShape (fun j => (P.point j:ℝ)) (fun i => (P.xyz i:ℝ)) := by
  norm_num [PeakParameters.fee,dddFeeShape,Fin.sum_univ_three,Rat.cast_add,Rat.cast_sub,Rat.cast_mul]

/-- Original finite checks strictly bound the full mixed score with all caps, betas and multipliers retained. -/
theorem mixed_peak_knot_strict {ι : Type*} [Fintype ι]
    (P : ι → PeakParameters) (rows : ι → Row) (xyz : Fin 3 → ℚ)
    (sameXYZ : ∀ v,(P v).xyz=xyz) (k : Fin 5)
    (hbind : ∀ v,(P v).check k (rows v)=true) (hcheck : ∀ v,(rows v).check=true)
    (w : ι → ℝ) (bar : Fin 3 → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (hn : ∀ j,(∑ v,w v*((P v).point j:ℝ))=bar j) (y : ℕ → ℕ → ℝ)
    (hY : ∀ i,i<3 → ∀ j,j<4 → 0 ≤ y i j ∧ y i j ≤ (if j=0 then 2 else (mainInputCap k:ℝ))) :
    dddPeakFunctional bar (fun i => (xyz i:ℝ)) (fun i => ∑ v,w v*((P v).d i:ℝ))
      (fun j => ∑ v,w v*((P v).e j:ℝ)) (floorKnotT k) (curveKnotL k:ℝ) (peakKnotBeta k:ℝ)
      ((mainKnotFee curveKnotL k:ℝ)*dddFeeShape bar (fun i => (xyz i:ℝ)))
      (fun i j => y i.val j.val) <
      (2-(curveKnotL k:ℝ))*(∑ j,bar j)+(curveKnotL k:ℝ)+(∑ j,∑ v,w v*((P v).e j:ℝ)) := by
  let n (v : ι) (j : Fin 3) : ℝ := ((P v).point j:ℝ)
  let d (v : ι) (i : Fin 3) : ℝ := ((P v).d i:ℝ)
  let e (v : ι) (j : Fin 4) : ℝ := ((P v).e j:ℝ)
  let x (i : Fin 3) : ℝ := (xyz i:ℝ)
  have hstrict (v : ι) :
      dddPeakFunctional (n v) x (d v) (e v) (floorKnotT k) (curveKnotL k:ℝ)
        (peakKnotBeta k:ℝ) ((P v).fee k:ℝ) (fun i j => y i.val j.val) <
      (2-(curveKnotL k:ℝ))*(∑ j,n v j)+(curveKnotL k:ℝ)+(∑ j,e v j) := by
    have h := PeakParameters.functional_checked_support (hbind v) (hcheck v) y hY
    rw [(P v).functional_eq_ddd,(P v).target_cast,sameXYZ v] at h
    exact h
  have hupper := original_finite_strict_weighted_bounds w _ _ hw0 hw hstrict
  have hmix := weighted_ddd_peak_functional w n d e bar x (fun v => ((P v).fee k:ℝ))
    (floorKnotT k) (curveKnotL k:ℝ) (peakKnotBeta k:ℝ) (fun i j => y i.val j.val) hw hn
  have htarget := weighted_ddd_peak_target w n e bar (curveKnotL k:ℝ) hw hn
  have hfee : (∑ v,w v*((P v).fee k:ℝ))=(mainKnotFee curveKnotL k:ℝ)*dddFeeShape bar x := by
    have hv (v : ι) : ((P v).fee k:ℝ)=(mainKnotFee curveKnotL k:ℝ)*dddFeeShape (n v) x := by
      simpa only [sameXYZ v,n,x] using (P v).fee_cast k
    simp_rw [hv]
    calc
      _ = (mainKnotFee curveKnotL k:ℝ)*(∑ v,w v*dddFeeShape (n v) x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [weighted_ddd_fee_shape w n bar x hn]
  rw [hmix,htarget,hfee] at hupper
  exact hupper

end HlawkaSchatten.AboveExponent.Checks.MainPeak
