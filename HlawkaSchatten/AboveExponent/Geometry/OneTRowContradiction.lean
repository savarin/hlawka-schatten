/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Geometry.OneTCostRescaling
public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherSideUniform
public import HlawkaSchatten.AboveExponent.Calculus.OneTAngularCost
public import HlawkaSchatten.AboveExponent.Calculus.OneTJointWeights

/-!
# The original high one-T row contradiction

All scalar envelopes, finite side data and joint cap comparisons are
discharged. The remaining hypotheses are literal actual-column identities.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Checks.HighFinal

/-- Original same-norm column equations and the actual cost identity contradict every checked high row. -/
theorem oneT_row_contradiction (row : Fin 6) {s x g z t t' a b m d d' J J' L Delta : ℝ}
    (hs : 2 ≤ s) (hsU : s ≤ ((parameterAt row).U : ℝ))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hzg : z ≤ g) (ht : x ≤ t) (ht' : g ≤ t')
    (hangular : x ^ s + g ^ s = 1 + z ^ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < m) (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (hJ : 0 ≤ J) (hJ' : 0 ≤ J')
    (hgeom : m * (x - z) = b * (t - x) + d * x)
    (hgeom' : m * (g - z) = a * (t' - g) + d' * g)
    (hdef : min b m * J / s ≤ d) (hdef' : min a m * J' / s ≤ d')
    (hjoint : 2 / ((3 : ℝ) ^ (s - 1) * (1 + 2 * z ^ 2 / 3)) ≤ J + J')
    (hL : 0 < L) (hLL : L ≤ ((parameterAt row).L : ℝ))
    (hDelta : ((parameterAt row).D : ℝ) ≤ Delta)
    (hcost : m * (L * (1 - z) - Delta) =
      b * (L * (t - positiveColumnResponse s x t) +
        (1 - L) * (1 - positiveColumnResponse s x t) + Delta) + d +
      a * (L * (t' - positiveColumnResponse s g t') +
        (1 - L) * (1 - positiveColumnResponse s g t') + Delta) + d') : False := by
  let P := parameterAt row
  let i := min (P.v : ℝ) ((P.h : ℝ) * J)
  let j := min (P.v : ℝ) ((P.h : ℝ) * J')
  let w := min ((P.v : ℝ) / 2) (((sideNAt row : ℝ) / 2) / (1 + 2 * z ^ 2 / 3))
  let F := (x - z) * ((P.L : ℝ) - ((P.k : ℝ) - i) * (1 - x))
  let G := (g - z) * ((P.L : ℝ) - ((P.k : ℝ) - j) * (1 - g))
  have hs1 : 1 < s := by linarith only [hs]
  have hP := support_parameter_domain row
  have hN := side_row_real_guards row
  have hv : (0 : ℝ) < P.v := by exact_mod_cast hP.2.2.1
  have hh : (0 : ℝ) < P.h := by exact_mod_cast hP.2.1
  have hvk : (P.v : ℝ) < P.k := by exact_mod_cast hP.2.2.2.1
  have hkL : (P.k : ℝ) ≤ P.L := by exact_mod_cast hP.2.2.2.2.1
  have hL0 : (0 : ℝ) < P.L := (hv.trans hvk).trans_le hkL
  have hD : (0 : ℝ) < P.D := by
    exact_mod_cast (side_family_domain row false (by intro h; cases h)).2.2.2.1
  have hN0 : (0 : ℝ) ≤ sideNAt row := by exact_mod_cast hN.1.le
  have hw := oneT_clipped_joint_weights hsU hh.le hv.le hN0 hJ hJ' hN.2.2.2 hjoint
  change 0 ≤ w ∧ w ≤ (P.v : ℝ) / 2 ∧ 2 * w ≤ i + j at hw
  have hi : 0 ≤ i := le_min hv.le (mul_nonneg hh.le hJ)
  have hj : 0 ≤ j := le_min hv.le (mul_nonneg hh.le hJ')
  have hwk : w < (P.k : ℝ) := by linarith only [hw.2.1, hv, hvk]
  have hy := positiveColumnResponse_mem_unit hs1 hx ht
  have hy' := positiveColumnResponse_mem_unit hs1 hg ht'
  have hfirst := oneT_row_capped_pair_transfer row hs1 hsU hx ⟨hz, hzx⟩ ht hJ hb hm.le hd hgeom hdef
  have hsecond := oneT_row_capped_pair_transfer row hs1 hsU hg ⟨hz, hzg⟩ ht' hJ' ha hm.le hd' hgeom' hdef'
  have hrho : 0 ≤ L / (P.L : ℝ) := (div_pos hL hL0).le
  have hscale := oneT_pair_cost_rescale (t := t) hL.le hL0 hLL hD.le hDelta hy.2 hb hd
  have hscale' := oneT_pair_cost_rescale (t := t') hL.le hL0 hLL hD.le hDelta hy'.2 ha hd'
  have hupper : (L / (P.L : ℝ)) * m * (F + G) ≤ m * (L * (1 - z) - Delta) := by
    calc
      _ = (L / (P.L : ℝ)) * (m * F) + (L / (P.L : ℝ)) * (m * G) := by ring
      _ ≤ _ := by
        convert! add_le_add
          ((mul_le_mul_of_nonneg_left hfirst hrho).trans hscale)
          ((mul_le_mul_of_nonneg_left hsecond hrho).trans hscale') using 1 <;>
          dsimp only [F, G] <;> ring
      _ = _ := by linarith only [hcost]
  have hnormalized := oneT_normalized_cost_upper hL hL0 hLL hD.le hDelta hm hupper
  have hangle := oneT_angular_geometry hs hx hg hz hzx hzg hangular
  have hz1 : z ≤ 1 := hzx.trans hx.2
  have hside := oneT_side_row_angular row ⟨hz, hz1⟩ ⟨abs_nonneg _, hangle.2.2.1⟩
  exact oneT_angular_cost_contradiction hs hx hg hz hzx hzg hangular hkL hw.1 hwk hi hj hw.2.2 hD
    hnormalized hside

end HlawkaSchatten.AboveExponent
