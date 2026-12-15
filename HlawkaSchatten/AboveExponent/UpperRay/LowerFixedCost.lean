module

public import HlawkaSchatten.AboveExponent.UpperRay.HolderLowerV2
public import HlawkaSchatten.AboveExponent.UpperRay.LowerFixedAnchorV2
public import HlawkaSchatten.AboveExponent.Cyclic.CostValues

/-! The original fixed-p lower cyclic cost from Appendix Q6, on its whole parameter interval. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction Set

theorem cyclic_pair_quarter_bound {p t : ℝ} (hp : 0 < p)
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    cyclicB p t ≤ 2 * (1 + 2 * (1 / 4 : ℝ) ^ p) ^ (1 / p) := by
  have hbase : 0 ≤ 1 + 2 * (1 / 4 : ℝ) ^ p := by positivity
  have hright : 0 ≤ 2 * (1 + 2 * (1 / 4 : ℝ) ^ p) ^ (1 / p) := by positivity
  apply (Real.rpow_le_rpow_iff (cyclicB_nonneg p t) hright hp).mp
  rw [cyclicB_rpow hp,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hbase (1 / p)),
    ← Real.rpow_mul hbase,
    show (1 / p) * p = 1 by field_simp [hp.ne'], Real.rpow_one]
  have ht : |1 - t| ≤ (1 / 2 : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht1)]
    linarith
  have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t)) ht hp.le
  have hprod : (2 : ℝ) ^ p * (1 / 4 : ℝ) ^ p = (1 / 2 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  nlinarith only [hpow, hprod]

theorem fixed_cyclic_lower_cost {t : ℝ}
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    0 < cyclicCostPerInput (17 / 4 : ℝ) (317 / 500 : ℝ) t := by
  let b : ℝ := (317 / 500 : ℝ) * (1 / 3 : ℝ) ^ (13 / 17 : ℝ)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hfactor : (1 / 3 : ℝ) ^ (13 / 17 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hbA : b ≤ (683 / 500 : ℝ) := by dsimp only [b]; nlinarith only [hfactor]
  have hpq : (17 / 4 : ℝ).HolderConjugate (17 / 13 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hbp : b ^ (17 / 13 : ℝ) = (317 / 500 : ℝ) ^ (17 / 13 : ℝ) / 3 := by
    dsimp only [b]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 317 / 500)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (13 / 17 : ℝ)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num <;> ring
  have hh := holder_two_plus_parameter hpq (by norm_num : (0 : ℝ) < 683 / 500)
    hb hbA (by linarith : 0 ≤ t)
  rw [hbp] at hh
  norm_num at hh
  have hcyc : cyclicA (17 / 4 : ℝ) t = (2 + t ^ (17 / 4 : ℝ)) ^ (4 / 17 : ℝ) := by
    unfold cyclicA
    norm_num
    rw [add_comm]
  rw [← hcyc] at hh
  have hroot : (3 : ℝ) ^ (4 / 17 : ℝ) / 3 = (1 / 3 : ℝ) ^ (13 / 17 : ℝ) := by
    calc
      _ = (3 : ℝ) ^ ((4 / 17 : ℝ) - 1) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
      _ = (3 : ℝ) ^ (-(13 / 17 : ℝ)) := by congr 1; norm_num
      _ = _ := by
        rw [Real.rpow_neg_eq_inv_rpow]
        norm_num
  have hlinear : (317 / 500 : ℝ) * (3 : ℝ) ^ (4 / 17 : ℝ) / 3 = b := by
    dsimp only [b]
    rw [mul_div_assoc, hroot]
  have hcost : cyclicCostPerInput (17 / 4 : ℝ) (317 / 500 : ℝ) t =
      (683 / 500 : ℝ) * cyclicA (17 / 4 : ℝ) t + b * (2 - t) - cyclicB (17 / 4 : ℝ) t := by
    have hl := congrArg (fun v : ℝ => v * (2 - t)) hlinear
    unfold cyclicCostPerInput
    norm_num <;> nlinarith only [hl]
  have hn := fixed_lower_trial_constant
  have hB := cyclic_pair_quarter_bound (by norm_num : (0 : ℝ) < 17 / 4) ht0 ht1
  norm_num at hB
  rw [hcost]
  dsimp only [b] at hh ⊢
  nlinarith only [hh, hn, hB]

end HlawkaSchatten.AboveExponent.UpperRay
