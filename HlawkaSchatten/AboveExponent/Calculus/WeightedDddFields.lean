/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Original length-first weighted coefficient and fee transport -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open scoped BigOperators

/-- Any literal linear form uses exactly the SAME coordinate-reconstructing weights. -/
theorem weighted_linear_form_exact {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (n : ι → κ → ℝ) (bar : κ → ℝ)
    (hn : ∀ j,(∑ v,w v*n v j)=bar j) (c : κ → ℝ) :
    (∑ v,w v*(∑ j,c j*n v j))=∑ j,c j*bar j := by
  classical
  calc
    _ = ∑ v,∑ j,w v*(c j*n v j) := by simp_rw [Finset.mul_sum]
    _ = ∑ j,∑ v,w v*(c j*n v j) := Finset.sum_comm
    _ = ∑ j,c j*(∑ v,w v*n v j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by simp_rw [hn]

noncomputable def dddCoefficient (n xyz : Fin 3 → ℝ) (g : ℝ) (j : Fin 4) (i : Fin 3) : ℝ :=
  ![g*xyz i,n 0*(if i=0 then g*xyz i else 1-g*xyz i),
    n 1*(if i=1 then g*xyz i else 1-g*xyz i),n 2*(if i=2 then g*xyz i else 1-g*xyz i)] j

/-- With xyz fixed on the original cell, every coefficient commutes with the SAME length mixture. -/
theorem weighted_ddd_coefficient {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n : ι → Fin 3 → ℝ) (bar xyz : Fin 3 → ℝ) (g : ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j) (j : Fin 4) (i : Fin 3) :
    (∑ v,w v*dddCoefficient (n v) xyz g j i)=dddCoefficient bar xyz g j i := by
  classical
  have hrow (k : Fin 3) (c : ℝ) : (∑ v,w v*(n v k*c))=bar k*c := by
    calc
      _ = (∑ v,w v*n v k)*c := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [hn]
  fin_cases j
  · change (∑ v,w v*(g*xyz i))=g*xyz i
    rw [← Finset.sum_mul,hw,one_mul]
  · exact hrow 0 (if i=0 then g*xyz i else 1-g*xyz i)
  · exact hrow 1 (if i=1 then g*xyz i else 1-g*xyz i)
  · exact hrow 2 (if i=2 then g*xyz i else 1-g*xyz i)

noncomputable def dddFeeShape (n xyz : Fin 3 → ℝ) : ℝ :=
  ∑ i,xyz i*((∑ j,n j)-n i)

/-- The original complementary-own-norm fee is a literal linear form in the three lengths. -/
theorem ddd_fee_shape_linear (n xyz : Fin 3 → ℝ) :
    dddFeeShape n xyz=∑ j,((∑ i,xyz i)-xyz j)*n j := by
  simp only [dddFeeShape,Fin.sum_univ_three]
  ring

/-- The original fee uses the SAME length reconstruction, without replacing its own norms. -/
theorem weighted_ddd_fee_shape {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n : ι → Fin 3 → ℝ) (bar xyz : Fin 3 → ℝ)
    (hn : ∀ j,(∑ v,w v*n v j)=bar j) :
    (∑ v,w v*dddFeeShape (n v) xyz)=dddFeeShape bar xyz := by
  simp_rw [ddd_fee_shape_linear]
  exact weighted_linear_form_exact w n bar hn _

/-- The original common target and all bonus weights survive the same length-first mixture. -/
theorem weighted_ddd_target {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n : ι → Fin 3 → ℝ) (bar : Fin 3 → ℝ) (e f : ι → ℝ) (L : ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j) :
    (∑ v,w v*((2-L)*(∑ j,n v j)+L+e v+f v))=
      (2-L)*(∑ j,bar j)+L+(∑ v,w v*e v)+(∑ v,w v*f v) := by
  classical
  have hS : (∑ v,w v*(∑ j,n v j))=∑ j,bar j := by
    simpa only [one_mul] using weighted_linear_form_exact w n bar hn (fun _ => 1)
  let ns : ι → Fin 4 → ℝ := fun v => ![∑ j,n v j,1,e v,f v]
  let bs : Fin 4 → ℝ := ![∑ j,bar j,1,∑ v,w v*e v,∑ v,w v*f v]
  have hh (j : Fin 4) : (∑ v,w v*ns v j)=bs j := by
    fin_cases j
    · simpa [ns,bs] using hS
    · simpa [ns,bs] using hw
    · simp [ns,bs]
    · simp [ns,bs]
  have h := weighted_linear_form_exact w ns bs hh (![2-L,L,1,1]:Fin 4 → ℝ)
  simpa [ns,bs,Fin.sum_univ_four,add_assoc] using h

end HlawkaSchatten.AboveExponent
