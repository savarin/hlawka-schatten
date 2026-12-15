module

public import HlawkaSchatten.AboveExponent.UpperRay.PowerRemainderLowerV2
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import HlawkaSchatten.ScalarBregman

/-! Original Q7 pair divided-power mean, defined by its integral also at coincidence. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open MeasureTheory Set Calculus

noncomputable def pairChordAverage (p x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, |1 + t * (x - 1)| ^ (p - 1)

theorem pair_chord_pos {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 + t * (x - 1) := by
  by_cases hx1 : x ≤ 1
  · nlinarith only [hx, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hx1)]
  · have h := mul_nonneg ht.1 (show 0 ≤ x - 1 by linarith only [hx1])
    linarith only [h]

theorem integral_unit_affine (c b : ℝ) :
    (∫ t in (0 : ℝ)..1, c + b * t) = c + b / 2 := by
  have hi0 : IntervalIntegrable (fun _ : ℝ => c) volume 0 1 := continuous_const.intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun t : ℝ => b * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const_mul]
  norm_num <;> ring

theorem pairChordAverage_normalization {p x : ℝ} (hp : 2 < p) (hx : 0 < x) :
    p * (1 - x) * pairChordAverage p x = 1 - x ^ p := by
  have hD : Continuous (fun z : ℝ => p * |z| ^ (p - 2) * z) :=
    (continuous_const.mul (continuous_id.abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p - 2)))).mul continuous_id
  have hc := hD.comp (by fun_prop : Continuous (fun t : ℝ => 1 + t * (x - 1)))
  have ht := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (f := fun z : ℝ => |z| ^ p) (f' := fun z : ℝ => p * |z| ^ (p - 2) * z)
    (z₀ := (1 : ℝ)) (z₁ := x - 1)
    (by convert! hc.continuousOn using 1 <;> simp only [smul_eq_mul, Function.comp_def])
    (fun t _ => hasDerivAt_abs_rpow _ (by linarith : 1 < p))
  have hi : (∫ t in (0 : ℝ)..1, p * |1 + t * (x - 1)| ^ (p - 2) * (1 + t * (x - 1))) =
      p * pairChordAverage p x := by
    rw [pairChordAverage, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    have hv := pair_chord_pos hx ht'
    change p * |1 + t * (x - 1)| ^ (p - 2) * (1 + t * (x - 1)) =
      p * |1 + t * (x - 1)| ^ (p - 1)
    rw [abs_of_pos hv]
    have he : (1 + t * (x - 1)) ^ (p - 2) * (1 + t * (x - 1)) =
        (1 + t * (x - 1)) ^ (p - 1) := by
      rw [← Real.rpow_add_one hv.ne']
      congr 1
      ring
    simpa only [mul_assoc] using congrArg (fun z : ℝ => p * z) he
  have he : 1 + (x - 1) = x := by ring
  simp only [smul_eq_mul, he, abs_of_pos hx, abs_one, Real.one_rpow] at ht
  rw [hi] at ht
  nlinarith only [ht]

theorem pairChordAverage_jensen {p x : ℝ} (hp : 2 ≤ p) (hx : 0 < x) :
    ((1 + x) / 2) ^ (p - 1) ≤ pairChordAverage p x := by
  let m : ℝ := (1 + x) / 2
  let B : ℝ := (p - 1) * m ^ (p - 1) / m
  have hm : 0 < m := by dsimp only [m]; positivity
  have hL : Continuous (fun t : ℝ => m ^ (p - 1) + B * (1 + t * (x - 1) - m)) := by fun_prop
  have hR : Continuous (fun t : ℝ => |1 + t * (x - 1)| ^ (p - 1)) :=
    (by fun_prop : Continuous (fun t : ℝ => 1 + t * (x - 1))).abs.rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ p - 1))
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hL.intervalIntegrable _ _) (hR.intervalIntegrable _ _)
    (fun t ht => by
      rw [abs_of_pos (pair_chord_pos hx ht)]
      exact rpow_positive_tangent (by linarith : 1 ≤ p - 1) (pair_chord_pos hx ht).le hm)
  have he : (fun t : ℝ => m ^ (p - 1) + B * (1 + t * (x - 1) - m)) =
      (fun t => (m ^ (p - 1) + B * (1 - m)) + (B * (x - 1)) * t) := by funext t; ring
  rw [he, integral_unit_affine] at hi
  change m ^ (p - 1) + B * (1 - m) + B * (x - 1) / 2 ≤ pairChordAverage p x at hi
  change m ^ (p - 1) ≤ pairChordAverage p x
  have hzero : B * (1 - m) + B * (x - 1) / 2 = 0 := by dsimp only [m]; ring
  nlinarith only [hi, hzero]

theorem pairChordAverage_ge_power {p x : ℝ} (hp : 2 ≤ p) (hx : 0 < x) :
    x ^ ((p - 1) / 2) ≤ pairChordAverage p x := by
  let m : ℝ := (1 + x) / 2
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hx2 : x ≤ m ^ 2 := by dsimp only [m]; nlinarith only [sq_nonneg (x - 1)]
  have hr := Real.rpow_le_rpow hx.le hx2 (by linarith : 0 ≤ (p - 1) / 2)
  have he : (m ^ 2) ^ ((p - 1) / 2) = m ^ (p - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  rw [he] at hr
  exact hr.trans (pairChordAverage_jensen hp hx)

theorem pairChordAverage_trapezoid {p x : ℝ} (hp : 2 ≤ p) (hx : 0 < x) :
    pairChordAverage p x ≤ (1 + x ^ (p - 1)) / 2 := by
  have hR : Continuous (fun t : ℝ => |1 + t * (x - 1)| ^ (p - 1)) :=
    (by fun_prop : Continuous (fun t : ℝ => 1 + t * (x - 1))).abs.rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ p - 1))
  have hL : Continuous (fun t : ℝ => (1 - t) + t * x ^ (p - 1)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hR.intervalIntegrable _ _) (hL.intervalIntegrable _ _)
    (fun t ht => by
      have h := (convexOn_abs_rpow (by linarith : 1 ≤ p - 1)).2
        (show (1 : ℝ) ∈ Set.univ by trivial) (show x ∈ Set.univ by trivial)
        (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = (1 : ℝ) by ring)
      have he : 1 + t * (x - 1) = (1 - t) * 1 + t * x := by ring
      rw [he]
      simpa only [smul_eq_mul, abs_one, Real.one_rpow, abs_of_pos hx, mul_one] using h)
  have he : (fun t : ℝ => (1 - t) + t * x ^ (p - 1)) =
      (fun t => 1 + (x ^ (p - 1) - 1) * t) := by funext t; ring
  rw [he, integral_unit_affine] at hi
  change pairChordAverage p x ≤ _ at hi
  linarith only [hi]

theorem pairChordAverage_excess_upper {p x : ℝ} (hp : 2 ≤ p) (hx : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ pairChordAverage p x - x ^ (p - 1) ∧
      pairChordAverage p x - x ^ (p - 1) ≤ (p - 1) * (1 - x) / 2 := by
  have hpow : x ^ (p - 1) ≤ x ^ ((p - 1) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge' hx.le hx1 (by linarith : 0 ≤ (p - 1) / 2) (by linarith)
  have hlow := hpow.trans (pairChordAverage_ge_power hp hx)
  have hup := pairChordAverage_trapezoid hp hx
  have hbern := one_add_mul_self_le_rpow_one_add
    (s := x - 1) (by linarith : -1 ≤ x - 1) (by linarith : 1 ≤ p - 1)
  rw [show (1 : ℝ) + (x - 1) = x by ring] at hbern
  constructor <;> nlinarith only [hlow, hup, hbern]

end HlawkaSchatten.AboveExponent.UpperRay
