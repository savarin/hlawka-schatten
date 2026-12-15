module

public import HlawkaSchatten.AboveExponent.UpperRay.CyclicZBoundsV5
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Actual fixed-parameter z derivatives, without differentiating a minimizing branch. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten.DiagonalConstruction

theorem cyclicZ_eq_exp {p t : ℝ} (ht : 0 ≤ t) :
    cyclicZ p t = ((2 - t) / 3) *
      Real.exp ((Real.log 3 - Real.log (2 + t ^ p)) / p) := by
  have hbase : 0 < 2 + t ^ p := by positivity
  have he : (3 : ℝ) ^ (1 / p) / cyclicA p t =
      (3 / (2 + t ^ p)) ^ (1 / p) := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) hbase.le]
    simp only [cyclicA, add_comm]
  unfold cyclicZ
  rw [he, Real.rpow_def_of_pos (div_pos (by norm_num) hbase),
    Real.log_div (by norm_num : (3 : ℝ) ≠ 0) hbase.ne']
  congr 2
  ring

theorem cyclicZ_hasDerivAt_rate {p t : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht0 : (1 / 2 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    ∃ dz : ℝ, HasDerivAt (fun z : ℝ => cyclicZ z t) dz p ∧
      -(203 / 500 : ℝ) / p ^ 2 * cyclicZ p t ≤ dz := by
  have hp0 : 0 < p := by linarith
  have htpos : 0 < t := by linarith
  let N : ℝ :=
    (-(t ^ p * Real.log t / (2 + t ^ p))) * p -
      (Real.log 3 - Real.log (2 + t ^ p))
  have hbase : 0 < 2 + t ^ p := by positivity
  have hT := ((nonnegative_base_power_hasDerivAt htpos.le hp0).const_add 2).log hbase.ne'
  have hN := (hasDerivAt_const p (Real.log (3 : ℝ))).sub hT
  have hg : HasDerivAt (fun q : ℝ => (Real.log 3 - Real.log (2 + t ^ q)) / q)
      (N / p ^ 2) p := by
    convert! hN.div (hasDerivAt_id p) hp0.ne' using 1 <;>
      (try simp only [N, Pi.sub_apply, id_eq, zero_sub, mul_one]) <;> ring
  have hz : HasDerivAt (fun z : ℝ => cyclicZ z t)
      (cyclicZ p t * (N / p ^ 2)) p := by
    have hh := hg.exp.const_mul ((2 - t) / 3)
    convert! hh using 1
    · funext x
      exact cyclicZ_eq_exp htpos.le
    · rw [cyclicZ_eq_exp htpos.le]
      dsimp only [N]
      ring
  have hlogt : Real.log t ≤ 0 := Real.log_nonpos htpos.le ht1
  have hterm : 0 ≤ (-(t ^ p * Real.log t / (2 + t ^ p))) * p := by
    exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlogt) hbase.le)) hp0.le
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ 2 + t ^ p by linarith only [Real.rpow_nonneg htpos.le p])
  have hsplit : Real.log (3 : ℝ) - Real.log 2 = Real.log (3 / 2 : ℝ) :=
    (Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)).symm
  have hNlower : -(203 / 500 : ℝ) ≤ N := by
    dsimp only [N]
    linarith only [hterm, hlog, hsplit, log_three_halves_upper]
  have hr := div_le_div_of_nonneg_right hNlower (sq_nonneg p)
  have hm := mul_le_mul_of_nonneg_right hr
    (cyclicZ_pos (p := p) htpos.le (by linarith : t < 2)).le
  exact ⟨_, hz, by simpa only [mul_comm] using hm⟩

end HlawkaSchatten.AboveExponent.UpperRay
