/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Second derivatives of signed real powers through zero

Ported from `DiagonalConstruction.ScalarCentreSignedPower` at commit
`60e277b77d7a55d0ccd285ee4b17c51588e99ad9` (source SHA-256 `45477a3d`).
Only theorem names, namespace and this provenance note change; hypotheses and proofs are preserved.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Calculus

open Filter
open scoped Topology ContDiff

/-- The signed power slope is differentiable at every real coordinate when `p > 2`. -/
theorem hasDerivAt_signedPowerSlope {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => |y| ^ (p - 2) * y)
      ((p - 1) * |x| ^ (p - 2)) x := by
  have hp0 : 0 < p - 2 := by linarith
  by_cases hx : x = 0
  · subst x
    have hc : ContinuousAt (fun y : ℝ => |y| ^ (p - 2)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr hp0.le)
    have ht : Tendsto (fun y : ℝ => |y| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [hp0.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [show (p - 1) * |(0 : ℝ)| ^ (p - 2) = 0 by simp [hp0.ne']]
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have he : (fun t : ℝ => t⁻¹ •
        (|(0 : ℝ) + t| ^ (p - 2) * (0 + t) - |(0 : ℝ)| ^ (p - 2) * 0))
        =ᶠ[𝓝[≠] 0] (fun t : ℝ => |t| ^ (p - 2)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      simp only [zero_add, mul_zero, sub_zero, smul_eq_mul]
      field_simp [ht0]
    exact (tendsto_congr' he).2 ht
  · have ha : |x| ≠ 0 := abs_ne_zero.mpr hx
    have hs : (SignType.sign x : ℝ) * x = |x| := by
      rcases lt_or_gt_of_ne hx with hn | hn
      · simp [hn, abs_of_neg hn]
      · simp [hn, abs_of_pos hn]
    have hcancel : |x| ^ (p - 2 - 1) * (SignType.sign x : ℝ) * x =
        |x| ^ (p - 2) := by
      rw [mul_assoc, hs, ← Real.rpow_add_one ha]
      congr 1
      ring
    have h := ((hasDerivAt_abs hx).rpow_const (p := p - 2) (Or.inl ha)).mul
      (hasDerivAt_id x)
    have he : ((SignType.sign x : ℝ) * (p - 2) * |x| ^ (p - 2 - 1)) * x +
        |x| ^ (p - 2) * 1 = (p - 1) * |x| ^ (p - 2) := by
      calc
        _ = (p - 2) * (|x| ^ (p - 2 - 1) * (SignType.sign x : ℝ) * x) +
            |x| ^ (p - 2) := by ring
        _ = (p - 1) * |x| ^ (p - 2) := by rw [hcancel]; ring
    convert! h using 1
    simpa only [id_eq] using he.symm

/-- The signed slope is continuously differentiable, including at scalar zero. -/
theorem contDiff_signedPowerSlope {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 1 (fun x : ℝ => |x| ^ (p - 2) * x) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_signedPowerSlope hp x).differentiableAt, ?_⟩
  have he : deriv (fun x : ℝ => |x| ^ (p - 2) * x) =
      fun x => (p - 1) * |x| ^ (p - 2) :=
    funext fun x => (hasDerivAt_signedPowerSlope hp x).deriv
  rw [he]
  exact continuous_const.mul
    (continuous_abs.rpow_const fun _ => Or.inr (by linarith))

/-- The first derivative of an absolute power, in the signed-slope normalization. -/
theorem deriv_abs_rpow {p : ℝ} (hp : 2 < p) :
    deriv (fun x : ℝ => |x| ^ p) = fun x => p * (|x| ^ (p - 2) * x) := by
  funext x
  simpa only [mul_assoc] using (hasDerivAt_abs_rpow x (by linarith : 1 < p)).deriv

/-- Absolute real powers are `C²` on all of `ℝ` when `p > 2`. -/
theorem contDiff_two_abs_rpow {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 2 (fun x : ℝ => |x| ^ p) := by
  change ContDiff ℝ ((1 : ℕ∞ω) + 1) (fun x : ℝ => |x| ^ p)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun x => (hasDerivAt_abs_rpow x (by linarith : 1 < p)).differentiableAt,
    by simp, ?_⟩
  rw [deriv_abs_rpow hp]
  exact contDiff_const.mul (contDiff_signedPowerSlope hp)

/-- The exact second derivative, including zero coordinates. -/
theorem hasDerivAt_deriv_abs_rpow {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (deriv (fun y : ℝ => |y| ^ p))
      (p * (p - 1) * |x| ^ (p - 2)) x := by
  rw [deriv_abs_rpow hp]
  convert (hasDerivAt_signedPowerSlope hp x).const_mul p using 1; ring

end HlawkaSchatten.AboveExponent.Calculus
