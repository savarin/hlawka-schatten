module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicUpperBranchV2
public import HlawkaSchatten.AboveExponent.UpperRay.LowerFixedCost

/-! The fixed lower anchor pays the entire original cyclic parameter interval. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Set

theorem cyclicCost_strictMono_upper {p ell : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (hell : ell ≤ (639 / 1000 : ℝ)) :
    StrictMonoOn (cyclicCostPerInput p ell) (Icc (1 : ℝ) 2) := by
  have hp2 : 2 < p := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc (1 : ℝ) 2)
  · intro t ht
    exact (hasDerivAt_cyclicCostPerInput hp2 ell (by linarith [ht.1])).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_cyclicCostPerInput hp2 ell (by linarith [ht.1])).deriv]
    exact cyclicCostSlope_pos_upper hp hell ht.1.le ht.2.le

theorem fixed_cyclic_lower_cost_all {t : ℝ}
    (ht : t ∈ Icc (1 / 2 : ℝ) 2) :
    0 < cyclicCostPerInput (17 / 4 : ℝ) (317 / 500 : ℝ) t := by
  rcases le_total t 1 with hlow | hupp
  · exact fixed_cyclic_lower_cost ht.1 hlow
  · have hmono := (cyclicCost_strictMono_upper
      (by norm_num : (17 / 4 : ℝ) ≤ 17 / 4)
      (by norm_num : (317 / 500 : ℝ) ≤ 639 / 1000)).monotoneOn
    exact (fixed_cyclic_lower_cost (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 1)).trans_le
      (hmono (by norm_num : (1 : ℝ) ∈ Icc (1 : ℝ) 2) ⟨hupp, ht.2⟩ hupp)

theorem fixed_cyclic_reciprocal_lower :
    (317 / 500 : ℝ) < 1 / cyclicConstant (17 / 4 : ℝ) := by
  obtain ⟨t, ht, hmax⟩ := cyclic_maximum_attained (by norm_num : (1 : ℝ) < 17 / 4)
  have hcost := fixed_cyclic_lower_cost_all ht
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hd := cyclic_denominator_pos (by norm_num : (1 : ℝ) < 17 / 4) ht0
  have hpay : (317 / 500 : ℝ) * cyclicRatio (17 / 4 : ℝ) t < 1 := by
    unfold cyclicRatio
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2), ← mul_div_assoc]
    apply (div_lt_iff₀ hd).mpr
    unfold cyclicCostPerInput at hcost
    norm_num at hcost ⊢
    nlinarith only [hcost]
  rw [hmax] at hpay
  have hK : 0 < cyclicConstant (17 / 4 : ℝ) :=
    zero_lt_one.trans_le (one_le_cyclicConstant (by norm_num : (1 : ℝ) < 17 / 4))
  exact (lt_div_iff₀ hK).mpr hpay

end HlawkaSchatten.AboveExponent.UpperRay
