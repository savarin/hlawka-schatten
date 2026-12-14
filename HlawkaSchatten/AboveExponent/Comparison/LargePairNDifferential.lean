/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairLogSlopes

/-! # The differential identity of the actual forward logarithmic slope

The local algebraic expression is differentiated directly. The slope is
always that of the actual response; no independent jet is assumed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set Filter
open scoped Topology

private theorem forward_log_algebra {t Z ν H dZ dν dH A p N s a : ℝ}
    (ht : t ≠ 0) (hH : H ≠ 0) (hν : 1 - ν ≠ 0)
    (hZ : t * dZ = s * a * Z) (hdν : t * dν = -s * (1 + a) * ν)
    (hdH : t * dH = N * H) (hN : p + N = A * (Z * (1 - ν)) / H) :
    t * (((A * (dZ * (1 - ν) + Z * -dν)) * H -
      (A * (Z * (1 - ν))) * dH) / H ^ 2) =
      (p + N) * (s * a + s * (1 + a) * ν / (1 - ν) - N) := by
  have heZ : dZ = (s * a * Z) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hZ)
  have heν : dν = (-s * (1 + a) * ν) / t :=
    (eq_div_iff ht).2 (by simpa [mul_comm] using hdν)
  have heH : dH = (N * H) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdH)
  rw [heZ, heν, heH, hN]
  field_simp [ht, hH, hν]
  <;> ring

private theorem forward_slope_expression {p r C t : ℝ}
    (hp : 0 < p) (hr : 0 < r) (ht : 0 < t) (ht1 : t < 1)
    (hH : largePairH p r C t ≠ 0) :
    largePairN p r C t =
      C ^ (p - 1) * (largePairB p t ^ (1 - p) *
        (1 - largePairV p r t ^ (p - 1))) / largePairH p r C t - p := by
  have hb := largePairB_pos hp ht ht1
  have hv : largePairV p r t = largePairB p t * (r / t) := by
    unfold largePairV
    ring
  have hcancel : largePairB p t ^ (1 - p) * largePairV p r t ^ (p - 1) =
      (r / t) ^ (p - 1) := by
    rw [hv, Real.mul_rpow hb.le (div_pos hr ht).le, ← mul_assoc, ← Real.rpow_add hb]
    rw [show 1 - p + (p - 1) = (0 : ℝ) by ring, Real.rpow_zero, one_mul]
  have hh := largePairN_identity (r := r) (C := C) hp hr.le ht ht1 hH
  rw [← hcancel] at hh
  have he : C ^ (p - 1) *
      (largePairB p t ^ (1 - p) -
        largePairB p t ^ (1 - p) * largePairV p r t ^ (p - 1)) =
      C ^ (p - 1) * (largePairB p t ^ (1 - p) *
        (1 - largePairV p r t ^ (p - 1))) := by ring
  rw [he] at hh
  linarith only [hh]

/-- The original N ODE follows from the actual forward response and coordinate functions. -/
theorem largePairN_differential {p r C T : ℝ}
    (hp : 1 < p) (hr : 0 < r) (hT : 0 < T) (hT1 : T < 1)
    (hH : largePairH p r C T ≠ 0) (hν : largePairV p r T ^ (p - 1) ≠ 1) :
    T * deriv (largePairN p r C) T =
      (p + largePairN p r C T) *
        ((p - 1) * (T ^ p / (1 - T ^ p)) +
          (p - 1) * (1 + T ^ p / (1 - T ^ p)) *
            largePairV p r T ^ (p - 1) / (1 - largePairV p r T ^ (p - 1)) -
          largePairN p r C T) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hb := largePairB_pos hp0 hT hT1
  have hv : 0 < largePairV p r T := div_pos (mul_pos hb hr) hT
  have hB := (hasDerivAt_largePairB hp0 hT hT1).differentiableAt.hasDerivAt
  have hV := (hasDerivAt_largePairV (r := r) hp0 hT hT1).differentiableAt.hasDerivAt
  have hHH := (hasDerivAt_largePairH (r := r) (C := C) hp0 hT hT1).differentiableAt.hasDerivAt
  have hZ := hB.rpow_const (p := 1 - p) (Or.inl hb.ne')
  have hνd := hV.rpow_const (p := p - 1) (Or.inl hv.ne')
  let f : ℝ → ℝ := fun t => C ^ (p - 1) *
    (largePairB p t ^ (1 - p) * (1 - largePairV p r t ^ (p - 1))) /
      largePairH p r C t - p
  have hf := (((hZ.mul ((hasDerivAt_const T (1 : ℝ)).sub hνd)).const_mul
    (C ^ (p - 1))).div hHH hH).sub_const p
  change HasDerivAt f _ T at hf
  have hne : ∀ᶠ t in 𝓝 T, largePairH p r C t ≠ 0 :=
    hHH.continuousAt.eventually (eventually_ne_nhds hH)
  have he : largePairN p r C =ᶠ[𝓝 T] f := by
    filter_upwards [Ioo_mem_nhds hT hT1, hne] with t ht hHt
    exact forward_slope_expression hp0 hr ht.1 ht.2 hHt
  have hdf : deriv (largePairN p r C) T = deriv f T := he.deriv_eq
  have hdb := largePairB_log_derivative hp0 hT hT1
  have hdv : T * deriv (largePairV p r) T =
      -(1 + T ^ p / (1 - T ^ p)) * largePairV p r T := by
    rw [(hasDerivAt_largePairV (r := r) hp0 hT hT1).deriv]
    field_simp [hT.ne']
  have hdz : T * (deriv (largePairB p) T * (1 - p) *
      largePairB p T ^ (1 - p - 1)) =
      (p - 1) * (T ^ p / (1 - T ^ p)) * largePairB p T ^ (1 - p) := by
    calc
      _ = (1 - p) * largePairB p T ^ (1 - p - 1) *
          (T * deriv (largePairB p) T) := by ring
      _ = (1 - p) * largePairB p T ^ (1 - p - 1) *
          (-(T ^ p / (1 - T ^ p)) * largePairB p T) := by rw [hdb]
      _ = (p - 1) * (T ^ p / (1 - T ^ p)) *
          (largePairB p T ^ (1 - p - 1) * largePairB p T) := by ring
      _ = _ := by rw [← Real.rpow_add_one hb.ne', show 1 - p - 1 + 1 = 1 - p by ring]
  have hdν : T * (deriv (largePairV p r) T * (p - 1) *
      largePairV p r T ^ (p - 1 - 1)) =
      -(p - 1) * (1 + T ^ p / (1 - T ^ p)) * largePairV p r T ^ (p - 1) := by
    calc
      _ = (p - 1) * largePairV p r T ^ (p - 1 - 1) *
          (T * deriv (largePairV p r) T) := by ring
      _ = (p - 1) * largePairV p r T ^ (p - 1 - 1) *
          (-(1 + T ^ p / (1 - T ^ p)) * largePairV p r T) := by rw [hdv]
      _ = -(p - 1) * (1 + T ^ p / (1 - T ^ p)) *
          (largePairV p r T ^ (p - 1 - 1) * largePairV p r T) := by ring
      _ = _ := by rw [← Real.rpow_add_one hv.ne', show p - 1 - 1 + 1 = p - 1 by ring]
  have hdH : T * deriv (largePairH p r C) T =
      largePairN p r C T * largePairH p r C T := by
    unfold largePairN
    rw [div_mul_cancel₀ _ hH]
  have hN : p + largePairN p r C T = C ^ (p - 1) *
      (largePairB p T ^ (1 - p) * (1 - largePairV p r T ^ (p - 1))) /
        largePairH p r C T := by
    have hh := forward_slope_expression hp0 hr hT hT1 hH
    linarith only [hh]
  rw [hdf, hf.deriv]
  convert! forward_log_algebra hT.ne' hH (sub_ne_zero.mpr (Ne.symm hν)) hdz hdν hdH hN using 1 <;>
    simp only [Pi.sub_apply, Pi.mul_apply] <;> ring

end HlawkaSchatten.AboveExponent
