module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicRateBoundV2
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicParameterLog

/-! The original uniform 1.13 exponential reserve in the fixed .70 slope test. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay

theorem cyclic_slope_exponential_reserve {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    Real.exp ((43 / 50 : ℝ) * (1 - (17 / 4 : ℝ) / p) +
        Real.log (7 / 10 : ℝ) * (p - 17 / 4)) <
      (113 / 100 : ℝ) * ((17 / 4 : ℝ) / p) *
        Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4)) := by
  have hp0 : 0 < p := by linarith
  let x : ℝ := p / (17 / 4 : ℝ)
  let h : ℝ := (17 / 4 : ℝ) / p
  let E : ℝ := (43 / 50 : ℝ) * (1 - h) + Real.log (7 / 10 : ℝ) * (p - 17 / 4)
  let F : ℝ := Real.log x + E + (67 / 1000 : ℝ) * (p - 17 / 4)
  have hx : 0 < x := div_pos hp0 (by norm_num)
  have hh : 0 < h := div_pos (by norm_num) hp0
  have hinv : 1 / x = h := by dsimp only [x, h]; field_simp [hp0.ne']
  have hxh : x * h = 1 := by dsimp only [x, h]; field_simp [hp0.ne']
  have hdec : (Real.log (7 / 10 : ℝ) + (67 / 1000 : ℝ)) * (p - 17 / 4) ≤
      -(61 / 50 : ℝ) * (x - 1) := by
    have hm := mul_le_mul_of_nonneg_right log_seven_tenths_upper
      (show (0 : ℝ) ≤ p - 17 / 4 by linarith)
    dsimp only [x]
    nlinarith only [hm, hp]
  have hF : F ≤ Real.log x + (43 / 50 : ℝ) * (1 - 1 / x) -
      (61 / 50 : ℝ) * (x - 1) := by
    rw [hinv]
    dsimp only [F, E]
    nlinarith only [hdec]
  have hExp : Real.exp F < (113 / 100 : ℝ) :=
    (Real.exp_le_exp.mpr hF).trans_lt (cyclic_exp_cost_lt_113 hx)
  have hc : Real.exp ((67 / 1000 : ℝ) * (p - 17 / 4)) *
      Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4)) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have he : Real.exp F * (h * Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4))) = Real.exp E := by
    dsimp only [F]
    rw [Real.exp_add, Real.exp_add, Real.exp_log hx]
    calc
      _ = (x * h) * Real.exp E *
          (Real.exp ((67 / 1000 : ℝ) * (p - 17 / 4)) *
            Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4))) := by ring
      _ = Real.exp E := by rw [hxh, hc]; ring
  have hm := mul_lt_mul_of_pos_right hExp
    (mul_pos hh (Real.exp_pos (-(67 / 1000 : ℝ) * (p - 17 / 4))))
  rw [he] at hm
  change Real.exp E < (113 / 100 : ℝ) * h * Real.exp (-(67 / 1000 : ℝ) * (p - 17 / 4))
  simpa only [mul_assoc] using hm

end HlawkaSchatten.AboveExponent.UpperRay
