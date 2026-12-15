/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.AllRow
/-! # The original equation7 scalar row, with exact normalization and positive norm denominators -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

noncomputable def lengthTestRow (n : Fin 3 → ℝ) (Y Z : ℝ) (i j : Fin 3) : ℝ :=
  if j=i then -(n i)/Z else n j/Y

theorem normalized_member_power (p n D : ℝ) (hn : 0<n) (hD : 0<D) :
    |n/D|^p/n^(p-1)=n/D^p := by
  rw [abs_of_pos (div_pos hn hD),Real.div_rpow hn.le hD.le]
  calc
    (n^p/D^p)/n^(p-1)=(n^p/n^(p-1))/D^p := by ring
    _ = n/D^p := by
      rw [← Real.rpow_sub hn,show p-(p-1)=(1:ℝ) by ring,Real.rpow_one]

theorem length_test_row_total_algebra (n : Fin 3 → ℝ) (Y Z : ℝ) (i : Fin 3) :
    scalarTotal (lengthTestRow n Y Z i)=-(n i)/Z+((∑ j,n j)-n i)/Y := by
  fin_cases i <;> simp [scalarTotal,lengthTestRow,Fin.sum_univ_three] <;> ring

theorem length_test_row_power_sum {p Y Z : ℝ} (n : Fin 3 → ℝ) (i : Fin 3)
    (hn : ∀ j,0<n j) (hY : 0<Y) (hZ : 0<Z) :
    (∑ j,|lengthTestRow n Y Z i j|^p/(n j)^(p-1))=
      n i/Z^p+((∑ j,n j)-n i)/Y^p := by
  have hterm (j : Fin 3) : |lengthTestRow n Y Z i j|^p/(n j)^(p-1)=
      if j=i then n i/Z^p else n j/Y^p := by
    by_cases h : j=i
    · subst j
      simpa only [lengthTestRow,if_pos rfl,ite_true,neg_div,abs_neg] using normalized_member_power p (n i) Z (hn i) hZ
    · simpa only [lengthTestRow,if_neg h] using normalized_member_power p (n j) Y (hn j) hY
  simp_rw [hterm]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

theorem length_test_row_total {Y Z : ℝ} (n : Fin 3 → ℝ) (i : Fin 3)
    (hY : 0<Y) (hZ : 0<Z) (hYeq : Y=(∑ j,n j)-n i) (hZeq : Z=1+n i) :
    scalarTotal (lengthTestRow n Y Z i)=1/Z := by
  rw [length_test_row_total_algebra,←hYeq,div_self hY.ne']
  apply (eq_div_iff hZ.ne').mpr
  field_simp [hZ.ne']
  linarith only [hZeq]

theorem length_test_row_pair {Y Z : ℝ} (n : Fin 3 → ℝ) (i : Fin 3)
    (hY : 0<Y) (hZ : 0<Z) (hYeq : Y=(∑ j,n j)-n i) (hZeq : Z=1+n i) :
    scalarPair (lengthTestRow n Y Z i) i=1 := by
  rw [scalarPair,length_test_row_total n i hY hZ hYeq hZeq]
  simp only [lengthTestRow,if_pos rfl,ite_true]
  field_simp [hZ.ne']
  linarith only [hZeq]

end HlawkaSchatten.AboveExponent.UpperRay
