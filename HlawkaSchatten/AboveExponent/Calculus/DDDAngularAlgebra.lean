/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

/-! # The original all-negative column mass and total-charge algebra

These finite-dimensional scalar facts are applied to the same actual head
vector and all four actual unit rows. No length floor or peak bound enters.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set
open scoped BigOperators

noncomputable def dddCharges (ell : ℝ) : Fin 4 → ℝ := ![ell,2-ell,2-ell,2-ell]

theorem ddd_weight_power_sum_lower {ell q : ℝ} (hl0 : 0 ≤ ell) (hl1 : ell ≤ 1)
    (hq : 1 ≤ q) : 6-2*ell ≤ ∑ h : Fin 4, dddCharges ell h ^ q := by
  have hA1 : 1 ≤ 2-ell := by linarith only [hl1]
  have hc := (convexOn_rpow hq).2 hl0 (by linarith only [hl1] : 0 ≤ 2-ell)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1/2 : ℝ)*ell+(1/2)*(2-ell)=1 by ring,Real.one_rpow] at hc
  have ha := Real.self_le_rpow_of_one_le hA1 hq
  norm_num [dddCharges,Fin.sum_univ_succ]
  nlinarith only [hc,ha]

theorem ddd_head_mass_lower {ell q : ℝ} (hl0 : 0 ≤ ell) (hl1 : ell ≤ 1)
    (hq : 1 ≤ q) (z : Fin 3 → ℝ) (y : Fin 4 → Fin 3 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ h i, 0 ≤ y h i)
    (hcap : ∀ h i, dddCharges ell h * y h i ≤ 1)
    (hbudget : ∀ i, ∑ h : Fin 4, dddCharges ell h * y h i = 2)
    (hmass : ∀ h, ∑ i : Fin 3, z i * y h i ^ q = 1) :
    3-ell ≤ ∑ i : Fin 3, z i := by
  have hw (h : Fin 4) : 0 ≤ dddCharges ell h := by
    fin_cases h <;> simp only [dddCharges,Matrix.cons_val_zero',Matrix.cons_val_succ',
      Matrix.cons_val_fin_one] <;> linarith only [hl0,hl1]
  have hpower (h : Fin 4) :
      (∑ i : Fin 3, z i * (dddCharges ell h*y h i)^q) = dddCharges ell h^q := by
    have he (i : Fin 3) : z i*(dddCharges ell h*y h i)^q =
        dddCharges ell h^q*(z i*y h i^q) := by
      rw [Real.mul_rpow (hw h) (hy h i)]
      ring
    simp_rw [he]
    rw [← Finset.mul_sum,hmass h,mul_one]
  have hpoint (i : Fin 3) : (∑ h : Fin 4, (dddCharges ell h*y h i)^q) ≤ 2 := by
    calc
      _ ≤ ∑ h : Fin 4, dddCharges ell h*y h i :=
        Finset.sum_le_sum fun h _ => Real.rpow_le_self_of_le_one
          (mul_nonneg (hw h) (hy h i)) (hcap h i) hq
      _ = 2 := hbudget i
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hpoint i) (hz i)
  have heq : (∑ i : Fin 3, z i*(∑ h : Fin 4, (dddCharges ell h*y h i)^q)) =
      ∑ h : Fin 4, dddCharges ell h^q := by
    calc
      _ = ∑ i : Fin 3, ∑ h : Fin 4, z i*(dddCharges ell h*y h i)^q := by
        simp_rw [Finset.mul_sum]
      _ = ∑ h : Fin 4, ∑ i : Fin 3, z i*(dddCharges ell h*y h i)^q := Finset.sum_comm
      _ = _ := by simp_rw [hpower]
  have htwo : (∑ i : Fin 3, z i*2) = 2*(∑ i : Fin 3, z i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq,htwo] at hsum
  have hlo := ddd_weight_power_sum_lower hl0 hl1 hq
  linarith only [hlo,hsum]

theorem ddd_total_ratio_cap_of_head_mass {ell : ℝ} (z y : Fin 3 → ℝ)
    (hz : ∀ i, z i ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (hmass : 3-ell ≤ ∑ i : Fin 3, z i)
    (hcharge : ∀ i, ell*y i ≤ 1) (hweighted : ∀ i, z i*y i ≤ 1) :
    ∀ i, y i ≤ 2 := by
  intro i
  have hrest : (∑ j : Fin 3, z j)-z i ≤ 2 := by
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    fin_cases i <;> norm_num [Fin.sum_univ_three] <;> linarith only [h0,h1,h2]
  have hcoeff : 1-z i ≤ ell := by linarith only [hmass,hrest]
  have hh := mul_le_mul_of_nonneg_right hcoeff (hy i)
  have hcap := hcharge i
  have hw := hweighted i
  nlinarith only [hh,hcap,hw]

end HlawkaSchatten.AboveExponent
