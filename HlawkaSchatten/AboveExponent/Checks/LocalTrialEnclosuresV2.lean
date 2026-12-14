module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Tactic.Linarith

/-! Uniform exponent enclosures used by the four actual local-trial endpoint tests. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

noncomputable def trialNorm (m n x p : ℝ) : ℝ := (m + n * x ^ p) ^ (1 / p)

theorem trialNorm_one_le {m n x p : ℝ} (hm : 1 ≤ m) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hp : 0 < p) : 1 ≤ trialNorm m n x p := by
  have hb : 1 ≤ m + n * x ^ p := le_trans hm (le_add_of_nonneg_right
    (mul_nonneg hn (Real.rpow_nonneg hx _)))
  simpa only [trialNorm, Real.one_rpow] using
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hb (by positivity : 0 ≤ 1 / p))

theorem trialNorm_exponent_bounds {m n x e p E : ℝ} (hm : 1 ≤ m) (hn : 0 ≤ n)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (he : 0 < e) (hep : e ≤ p) (hpE : p ≤ E) :
    trialNorm m n x E ≤ trialNorm m n x p ∧
      trialNorm m n x p ≤ trialNorm m n x e := by
  have hp : 0 < p := he.trans_le hep
  have hE : 0 < E := hp.trans_le hpE
  have hxp : x ^ p ≤ x ^ e := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 he.le hep
  have hxE : x ^ E ≤ x ^ p := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 hp.le hpE
  have hb (u : ℝ) : 1 ≤ m + n * x ^ u :=
    le_trans hm (le_add_of_nonneg_right (mul_nonneg hn (Real.rpow_nonneg hx0 _)))
  have hEP : 1 / E ≤ 1 / p := one_div_le_one_div_of_le hp hpE
  have hpe : 1 / p ≤ 1 / e := one_div_le_one_div_of_le he hep
  constructor
  · unfold trialNorm
    calc
      (m + n * x ^ E) ^ (1 / E) ≤ (m + n * x ^ p) ^ (1 / E) :=
        Real.rpow_le_rpow ((by norm_num : (0 : ℝ) ≤ 1).trans (hb E))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxE hn)) (by positivity)
      _ ≤ (m + n * x ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow_of_exponent_le (hb p) hEP
  · unfold trialNorm
    calc
      (m + n * x ^ p) ^ (1 / p) ≤ (m + n * x ^ e) ^ (1 / p) :=
        Real.rpow_le_rpow ((by norm_num : (0 : ℝ) ≤ 1).trans (hb p))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxp hn)) (by positivity)
      _ ≤ (m + n * x ^ e) ^ (1 / e) :=
        Real.rpow_le_rpow_of_exponent_le (hb e) hpe

theorem coordinate_power_bounds {x norm lo hi e p E : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hnorm : 1 ≤ norm)
    (hlo : 0 < lo) (hloNorm : lo ≤ norm) (hNormHi : norm ≤ hi)
    (he : 1 ≤ e) (hep : e ≤ p) (hpE : p ≤ E) :
    (x / hi) ^ (E - 1) ≤ (x / norm) ^ (p - 1) ∧
      (x / norm) ^ (p - 1) ≤ (x / lo) ^ (e - 1) := by
  have hn : 0 < norm := lt_of_lt_of_le (by norm_num) hnorm
  have hh : 0 < hi := hn.trans_le hNormHi
  have hy0 : 0 ≤ x / norm := div_nonneg hx0 hn.le
  have hy1 : x / norm ≤ 1 := (div_le_one hn).mpr (hx1.trans hnorm)
  have hlow : x / hi ≤ x / norm := div_le_div_of_nonneg_left hx0 hn hNormHi
  have hhigh : x / norm ≤ x / lo := div_le_div_of_nonneg_left hx0 hlo hloNorm
  have he0 : 0 ≤ e - 1 := sub_nonneg.mpr he
  have hp0 : 0 ≤ p - 1 := sub_nonneg.mpr (he.trans hep)
  have hE0 : 0 ≤ E - 1 := sub_nonneg.mpr ((he.trans hep).trans hpE)
  constructor
  · exact (Real.rpow_le_rpow (div_nonneg hx0 hh.le) hlow hE0).trans
      (Real.rpow_le_rpow_of_exponent_ge' hy0 hy1 hp0 (sub_le_sub_right hpE 1))
  · exact (Real.rpow_le_rpow_of_exponent_ge' hy0 hy1 he0 (sub_le_sub_right hep 1)).trans
      (Real.rpow_le_rpow hy0 hhigh he0)

end HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
