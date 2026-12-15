/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.UpperRay.LengthTestRow
public import HlawkaSchatten.AboveExponent.UpperRay.ActualPairFloor
/-! # Original equation7 principal pair bound from an actual all-row variation -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

private theorem positive_power_ratio (p x : ℝ) (hx : 0 < x) :
    x/x^p=1/x^(p-1) := by
  rw [Real.rpow_sub hx,Real.rpow_one]
  field_simp [hx.ne']

/-- The original signed length row is paid by the actual globally valid coefficient, not assumed nonnegative. -/
theorem actual_upper_ray_pair_inverse_bound {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) :
    1/(lpNorm p (stationarityPair X.inputs i))^(p-1) ≤
      (2-sharpReciprocal p)/((∑ j,lpNorm p (X.inputs j))-lpNorm p (X.inputs i))^(p-1)+
        1/(1+lpNorm p (X.inputs i))^(p-1) := by
  let n (j : Fin 3) := lpNorm p (X.inputs j)
  let P (j : Fin 3) := lpNorm p (stationarityPair X.inputs j)
  let S := ∑ j,n j
  let Y := S-n i
  let Z := 1+n i
  let A := 2-sharpReciprocal p
  let r := lengthTestRow n Y Z i
  have hn (j : Fin 3) : 0 < n j := X.input_pos j
  have hY : 0 < Y := by
    have h0 := hn 0
    have h1 := hn 1
    have h2 := hn 2
    fin_cases i <;> simp [Y,S,Fin.sum_univ_three] <;> linarith only [h0,h1,h2]
  have hZ : 0 < Z := by dsimp only [Z];linarith only [hn i]
  have htot : scalarTotal r=1/Z := length_test_row_total n i hY hZ rfl rfl
  have hpair : scalarPair r i=1 := length_test_row_pair n i hY hZ rfl rfl
  have hpow := length_test_row_power_sum (p:=p) n i hn hY hZ
  change (∑ j,|r j|^p/(n j)^(p-1))=n i/Z^p+Y/Y^p at hpow
  have hcrit := upper_ray_above_critical hp
  have hp2 : 2 < p := by linarith only [hp]
  have hw : 0 < lpNorm p (stationarityTotal X.inputs) := by rw [X.total_one];norm_num
  have hc (a b c : Fin 4 → ℝ) := sharpReciprocal_cost_all hcrit a b c
  have hrow := rowForm_nonneg_of_cost_eq hp2 hc X.inputs X.cost_eq X.input_pos X.pair_pos hw r
  unfold rowForm at hrow
  rw [X.total_one] at hrow
  change 0 ≤ A*(∑ j,|r j|^p/(n j)^(p-1))+
    sharpReciprocal p*(|scalarTotal r|^p/(1:ℝ)^(p-1))-
      (∑ j,|scalarPair r j|^p/(P j)^(p-1)) at hrow
  rw [hpow,htot,Real.one_rpow,div_one,abs_of_pos (one_div_pos.mpr hZ),
    Real.div_rpow (by norm_num : (0:ℝ)≤1) hZ.le,Real.one_rpow] at hrow
  have hs : 1/(P i)^(p-1) ≤ ∑ j,|scalarPair r j|^p/(P j)^(p-1) := by
    have h := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun j => |scalarPair r j|^p/(P j)^(p-1))
      (fun j _ => div_nonneg (Real.rpow_nonneg (abs_nonneg (scalarPair r j)) p)
        (Real.rpow_nonneg (X.pair_pos j).le (p-1))) (Finset.mem_univ i)
    simpa only [hpair,abs_one,Real.one_rpow] using h
  have hfirst : 1/(P i)^(p-1) ≤ A*(n i/Z^p+Y/Y^p)+sharpReciprocal p/Z^p := by
    have hb : (∑ j,|scalarPair r j|^p/(P j)^(p-1)) ≤
        A*(n i/Z^p+Y/Y^p)+sharpReciprocal p*(1/Z^p) := by linarith only [hrow]
    simpa only [mul_one_div] using hs.trans hb
  have hl := sharp_upper_ray_reciprocal hp
  have hco : A*n i+sharpReciprocal p ≤ Z := by
    have h := mul_nonneg (show 0 ≤ 1-sharpReciprocal p by linarith only [hl.2.1,hl.2.2.1])
      (sub_nonneg.mpr (X.input_le_one i))
    dsimp only [A,Z,n]
    nlinarith only [h]
  have hfrac := div_le_div_of_nonneg_right hco (Real.rpow_nonneg hZ.le p)
  change 1/(P i)^(p-1) ≤ A/Y^(p-1)+1/Z^(p-1)
  calc
    _ ≤ A*(n i/Z^p+Y/Y^p)+sharpReciprocal p/Z^p := hfirst
    _ = A/Y^(p-1)+(A*n i+sharpReciprocal p)/Z^p := by
      rw [positive_power_ratio p Y hY]
      ring
    _ ≤ A/Y^(p-1)+Z/Z^p := add_le_add le_rfl hfrac
    _ = _ := by rw [positive_power_ratio p Z hZ]

/-- The complete first inequality of original equation7, with all actual positive power directions retained. -/
theorem actual_upper_ray_principal_pair_bound {p : ℝ} (hp : (17/4:ℝ) ≤ p)
    (X : SharpTriple p) (i : Fin 3) :
    ((2-sharpReciprocal p)/((∑ j,lpNorm p (X.inputs j))-lpNorm p (X.inputs i))^(p-1)+
      1/(1+lpNorm p (X.inputs i))^(p-1))^(-(1/(p-1))) ≤
        lpNorm p (stationarityPair X.inputs i) := by
  let R := (2-sharpReciprocal p)/((∑ j,lpNorm p (X.inputs j))-lpNorm p (X.inputs i))^(p-1)+
    1/(1+lpNorm p (X.inputs i))^(p-1)
  let P := lpNorm p (stationarityPair X.inputs i)
  have hP : 0 < P := X.pair_pos i
  have hs : 0 < p-1 := by linarith only [hp]
  have hpow : 0 < P^(p-1) := Real.rpow_pos_of_pos hP _
  have hinv : 1/P^(p-1) ≤ R := actual_upper_ray_pair_inverse_bound hp X i
  have hR : 0 < R := (one_div_pos.mpr hpow).trans_le hinv
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hR.le _) hP.le hs).mp
  rw [← Real.rpow_mul hR.le]
  have he : (-(1/(p-1)))*(p-1)=(-1:ℝ) := by field_simp [hs.ne']
  rw [he,Real.rpow_neg_one]
  rw [← one_div]
  apply (div_le_iff₀ hR).mpr
  have h := (div_le_iff₀ hpow).mp hinv
  nlinarith only [h]

end HlawkaSchatten.AboveExponent.UpperRay
