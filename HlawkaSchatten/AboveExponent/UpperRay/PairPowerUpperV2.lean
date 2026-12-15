module

public import HlawkaSchatten.AboveExponent.Calculus.PowerRemainder
public import Mathlib.Tactic.FieldSimp

/-! Original Q7 pair remainder upper fence, including signed off-diagonal coordinates. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open MeasureTheory Set Calculus

theorem powerRemainder_box_mono {p x y R a : ℝ} (hp : 2 < p)
    (hx : |x| ≤ R) (hy : 0 ≤ y) (hya : y ≤ a) :
    powerRemainder p x y ≤ powerRemainder p R a := by
  have ha : 0 ≤ a := hy.trans hya
  have hR : 0 ≤ R := (abs_nonneg x).trans hx
  have hc (X Y : ℝ) : Continuous (fun t : ℝ => (1 - t) * |Y + t * (X - Y)| ^ (p - 2)) :=
    (continuous_const.sub continuous_id).mul
      ((by fun_prop : Continuous (fun t : ℝ => Y + t * (X - Y))).abs.rpow_const
        (fun _ => Or.inr (by linarith : 0 ≤ p - 2)))
  unfold powerRemainder
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ p - 1)
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((hc x y).intervalIntegrable _ _) ((hc R a).intervalIntegrable _ _)
  intro t ht
  have hb : |y + t * (x - y)| ≤ a + t * (R - a) := by
    rcases abs_le.mp hx with ⟨hxl, hxu⟩
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_nonneg ht.1 (show 0 ≤ x + R by linarith only [hxl]),
        mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg hy ha)]
    · nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hxu),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hya)]
  have hRa : 0 ≤ a + t * (R - a) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) ha, mul_nonneg ht.1 hR]
  rw [abs_of_nonneg hRa]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hb (by linarith : 0 ≤ p - 2)) (sub_nonneg.mpr ht.2)

theorem powerRemainder_positive_separated_upper {p R a : ℝ} (hp : 2 < p)
    (ha : 0 ≤ a) (haR : a < R) :
    powerRemainder p R a ≤ R ^ (p - 2) / (p * (1 - a / R) ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hR : 0 < R := ha.trans_lt haR
  have hdiff : 0 < 1 - a / R := by have h := (div_lt_one hR).mpr haR; linarith
  have hidentity := abs_rpow_eq_linear_add_powerRemainder hp R a
  rw [abs_of_pos hR, abs_of_nonneg ha] at hidentity
  have hlin : 0 ≤ p * (a ^ (p - 2) * a) * (R - a) := by
    exact mul_nonneg (mul_nonneg hp0.le (mul_nonneg (Real.rpow_nonneg ha _) ha)) (sub_nonneg.mpr haR.le)
  have hraw : powerRemainder p R a * p * (R - a) ^ 2 ≤ R ^ p := by
    nlinarith only [hidentity, hlin, Real.rpow_nonneg ha p]
  have hpower : R ^ p = R ^ (p - 2) * R ^ 2 := by
    calc
      R ^ p = R ^ ((p - 2) + 2) := by congr 1; ring
      _ = R ^ (p - 2) * R ^ (2 : ℝ) := Real.rpow_add hR _ _
      _ = _ := by norm_num
  apply (le_div_iff₀ (mul_pos hp0 (sq_pos_of_pos hdiff))).mpr
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hR)).mp
  have he : (p * (1 - a / R) ^ 2) * R ^ 2 = p * (R - a) ^ 2 := by
    field_simp [hR.ne'] <;> ring
  calc
    _ = powerRemainder p R a * (p * (R - a) ^ 2) := by rw [mul_assoc, he]
    _ = powerRemainder p R a * p * (R - a) ^ 2 := by ring
    _ ≤ R ^ p := hraw
    _ = _ := hpower

theorem powerRemainder_pair_upper {p x y R : ℝ} (hp : 2 < p)
    (hx : |x| ≤ R) (hy : 0 ≤ y) (hya : y ≤ (3 / 20 : ℝ)) (hR : (3 / 20 : ℝ) < R) :
    powerRemainder p x y ≤ R ^ (p - 2) / (p * (1 - (3 / 20 : ℝ) / R) ^ 2) :=
  (powerRemainder_box_mono hp hx hy hya).trans
    (powerRemainder_positive_separated_upper hp (by norm_num) hR)

end HlawkaSchatten.AboveExponent.UpperRay
