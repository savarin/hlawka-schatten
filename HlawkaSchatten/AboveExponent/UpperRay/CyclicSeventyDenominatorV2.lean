module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicShiftedDecay
public import HlawkaSchatten.AboveExponent.UpperRay.CyclicLogGapV4
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The original fixed .70 norm denominator increases on the whole required upper ray. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

noncomputable def cyclicSeventyLogDen (p : ℝ) : ℝ :=
  ((p - 1) / p) * Real.log (2 + (7 / 10 : ℝ) ^ p)

theorem cyclicSeventyLogDen_hasDerivAt_pos {p : ℝ} (hp : 1 ≤ p) :
    ∃ r : ℝ, HasDerivAt cyclicSeventyLogDen r p ∧ 0 < r := by
  have hp0 : 0 < p := by linarith
  let c : ℝ := -Real.log (7 / 10 : ℝ)
  have hc : (71 / 200 : ℝ) ≤ c := by
    dsimp only [c]
    linarith only [log_seven_tenths_upper]
  have hPower : (7 / 10 : ℝ) ^ p = Real.exp (-c * p) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7 / 10)]
    congr 1
    dsimp only [c]
    ring
  have hbase : 0 < 2 + (7 / 10 : ℝ) ^ p := by positivity
  have hq : HasDerivAt (fun x : ℝ => (x - 1) / x) (1 / p ^ 2) p := by
    convert! ((hasDerivAt_id p).sub_const 1).div (hasDerivAt_id p) hp0.ne' using 1 <;>
      (try simp only [Pi.sub_apply, Pi.div_apply, id_eq, mul_one]) <;> ring
  have hL := ((nonnegative_base_power_hasDerivAt
    (by norm_num : (0 : ℝ) ≤ 7 / 10) hp0).const_add 2).log hbase.ne'
  have hraw : HasDerivAt cyclicSeventyLogDen
      (Real.log (2 + (7 / 10 : ℝ) ^ p) / p ^ 2 + ((p - 1) / p) *
        ((7 / 10 : ℝ) ^ p * Real.log (7 / 10 : ℝ) / (2 + (7 / 10 : ℝ) ^ p))) p := by
    convert! hq.fun_mul hL using 1 <;>
      (try simp only [cyclicSeventyLogDen, Pi.mul_apply, Function.comp_def]) <;> ring
  have he : Real.log (2 + (7 / 10 : ℝ) ^ p) / p ^ 2 + ((p - 1) / p) *
      ((7 / 10 : ℝ) ^ p * Real.log (7 / 10 : ℝ) / (2 + (7 / 10 : ℝ) ^ p)) =
      (Real.log (2 + (7 / 10 : ℝ) ^ p) -
        p * (p - 1) * c * (7 / 10 : ℝ) ^ p / (2 + (7 / 10 : ℝ) ^ p)) / p ^ 2 := by
    dsimp only [c]
    field_simp [hp0.ne', hbase.ne'] <;> ring
  rw [he] at hraw
  have hpen := cyclic_norm_denominator_penalty hp hc
  rw [← hPower] at hpen
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ 2 + (7 / 10 : ℝ) ^ p by
      linarith only [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) p])
  refine ⟨_, hraw, div_pos ?_ (sq_pos_of_pos hp0)⟩
  linarith only [hpen, hlog, log_two_gt_069]

theorem cyclic_seventy_denominator_lower {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) :
    (2 + (7 / 10 : ℝ) ^ (17 / 4 : ℝ)) ^ (13 / 17 : ℝ) ≤
      (2 + (7 / 10 : ℝ) ^ p) ^ ((p - 1) / p) := by
  have hm : StrictMonoOn cyclicSeventyLogDen (Ici (17 / 4 : ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (17 / 4 : ℝ))
    · intro q hq
      have hq' : (17 / 4 : ℝ) ≤ q := hq
      obtain ⟨r, hd, _hr⟩ := cyclicSeventyLogDen_hasDerivAt_pos (by linarith : 1 ≤ q)
      exact hd.continuousAt.continuousWithinAt
    · intro q hq
      have hq' : (17 / 4 : ℝ) ≤ q := interior_subset hq
      obtain ⟨r, hd, hr⟩ := cyclicSeventyLogDen_hasDerivAt_pos (by linarith : 1 ≤ q)
      rwa [hd.deriv]
  have hh := Real.exp_le_exp.mpr (hm.monotoneOn (le_refl (17 / 4 : ℝ)) hp hp)
  have he (q : ℝ) : Real.exp (cyclicSeventyLogDen q) =
      (2 + (7 / 10 : ℝ) ^ q) ^ ((q - 1) / q) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 + (7 / 10 : ℝ) ^ q)]
    congr 1
    unfold cyclicSeventyLogDen
    ring
  rw [he (17 / 4 : ℝ), he p] at hh
  norm_num at hh
  exact hh

end HlawkaSchatten.AboveExponent.UpperRay
