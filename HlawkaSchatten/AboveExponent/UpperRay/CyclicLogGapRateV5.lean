module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicLogGapV4

/-! The actual D-derivative bound, retaining zero complementary power at t = 1. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem cyclicLogGap_rate_lower {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    -(4 / 25 : ℝ) / p ≤ deriv (fun z : ℝ => cyclicLogGap z t) p := by
  have hp0 : 0 < p := by linarith
  have htpos : 0 < t := by linarith
  have hx : 0 ≤ t ^ p := Real.rpow_nonneg htpos.le p
  have hden : 0 < 2 + t ^ p := by positivity
  have hE := neg_mul_log_upper hx
  rw [Real.log_rpow htpos] at hE
  have hscaled : -(4 / 25 : ℝ) * (2 + t ^ p) ≤ p * (t ^ p * Real.log t) := by
    nlinarith only [hE]
  have hfirst : -(4 / 25 : ℝ) / p ≤ t ^ p * Real.log t / (2 + t ^ p) := by
    apply (le_div_iff₀ hden).mpr
    have hd : (-(4 / 25 : ℝ) * (2 + t ^ p)) / p ≤ t ^ p * Real.log t :=
      (div_le_iff₀ hp0).mpr (by nlinarith only [hscaled])
    convert hd using 1 <;> ring
  have hr0 : 0 ≤ (1 - t) / 2 := by linarith
  have hr1 : (1 - t) / 2 ≤ 1 := by linarith
  have hrlog : Real.log ((1 - t) / 2) ≤ 0 := Real.log_nonpos hr0 hr1
  have hnum : 2 * ((1 - t) / 2) ^ p * Real.log ((1 - t) / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hrlog
  have hsecond : 2 * ((1 - t) / 2) ^ p * Real.log ((1 - t) / 2) /
      (1 + 2 * ((1 - t) / 2) ^ p) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  rw [(cyclicLogGap_hasDerivAt hp0 htpos.le ht1).deriv]
  linarith only [hfirst, hsecond]

end HlawkaSchatten.AboveExponent.UpperRay
