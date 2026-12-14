/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairLogSlopes

/-! # The differential identity of the actual reverse logarithmic slope

Local equality with its algebraic expression supplies differentiability
of M; no second derivative or independent jet is assumed.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open Set Filter
open scoped Topology

private theorem reverse_log_algebra {t b d R db dd dR A p M L a : ℝ}
    (ht : t ≠ 0) (hb : b ≠ 0) (hR : R ≠ 0)
    (hdb : t * db = -a * b) (hdd : t * dd = L * d) (hdR : t * dR = M * R)
    (hM : p + M = A * (d / b) / R) :
    t * (((A * ((dd * b - d * db) / b ^ 2)) * R - (A * (d / b)) * dR) / R ^ 2) =
      (p + M) * (a + L - M) := by
  have hedb : db = (-a * b) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdb)
  have hedd : dd = (L * d) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdd)
  have hedR : dR = (M * R) / t := (eq_div_iff ht).2 (by simpa [mul_comm] using hdR)
  rw [hedb, hedd, hedR, hM]
  field_simp [ht, hb, hR]
  <;> ring

private theorem reverse_slope_expression {p r C κ t : ℝ}
    (hp : 0 < p) (ht : 0 < t) (ht1 : t < 1) (hR : largePairR p r C κ t ≠ 0) :
    largePairM p r C κ t =
      ((p - 1) * C * (largePairD p r κ t / largePairB p t)) / largePairR p r C κ t - p := by
  have hh := largePairM_identity (r := r) (C := C) (κ := κ) hp ht ht1 hR
  have hb := largePairB_pos hp ht ht1
  have he : ((p - 1) * C * ((largePairB p t)⁻¹ - κ * r / t)) / largePairR p r C κ t =
      ((p - 1) * C * (largePairD p r κ t / largePairB p t)) / largePairR p r C κ t := by
    unfold largePairD largePairV
    field_simp [ht.ne', hb.ne', hR]
    <;> ring
  rw [he] at hh
  linarith only [hh]

/-- The original ODE for M holds with the actual chart and reverse support response. -/
theorem largePairM_differential {p r C κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1)
    (hd : 0 < largePairD p r κ T) (hR : largePairR p r C κ T ≠ 0) :
    T * deriv (largePairM p r C κ) T =
      (p + largePairM p r C κ T) *
        (T ^ p / (1 - T ^ p) + largePairL p r κ T - largePairM p r C κ T) := by
  have hb := largePairB_pos hp hT hT1
  have hB := (hasDerivAt_largePairB hp hT hT1).differentiableAt.hasDerivAt
  have hD := (hasDerivAt_largePairD (r := r) (κ := κ) hp hT hT1).differentiableAt.hasDerivAt
  have hRR := (hasDerivAt_largePairR (r := r) (C := C) (κ := κ) hp hT hT1).differentiableAt.hasDerivAt
  let f : ℝ → ℝ := fun t =>
    ((p - 1) * C * (largePairD p r κ t / largePairB p t)) / largePairR p r C κ t - p
  have hf := (((hD.div hB hb.ne').const_mul ((p - 1) * C)).div hRR hR).sub_const p
  change HasDerivAt f _ T at hf
  have hne : ∀ᶠ t in 𝓝 T, largePairR p r C κ t ≠ 0 :=
    hRR.continuousAt.eventually (eventually_ne_nhds hR)
  have he : largePairM p r C κ =ᶠ[𝓝 T] f := by
    filter_upwards [Ioo_mem_nhds hT hT1, hne] with t ht hRt
    exact reverse_slope_expression (r := r) (C := C) (κ := κ) hp ht.1 ht.2 hRt
  have hdf : deriv (largePairM p r C κ) T = deriv f T := he.deriv_eq
  rw [hdf, hf.deriv]
  have hdb := largePairB_log_derivative hp hT hT1
  have hdd : T * deriv (largePairD p r κ) T =
      largePairL p r κ T * largePairD p r κ T :=
    (div_eq_iff hd.ne').1 (largePairD_log_derivative (r := r) (κ := κ) hp hT hT1 hd)
  have hdR : T * deriv (largePairR p r C κ) T =
      largePairM p r C κ T * largePairR p r C κ T := by
    unfold largePairM
    rw [div_mul_cancel₀ _ hR]
  have hM : p + largePairM p r C κ T =
      ((p - 1) * C * (largePairD p r κ T / largePairB p T)) / largePairR p r C κ T := by
    have hh := reverse_slope_expression (r := r) (C := C) (κ := κ) hp hT hT1 hR
    linarith only [hh]
  convert! reverse_log_algebra hT.ne' hb.ne' hR hdb hdd hdR hM using 1 <;> ring

end HlawkaSchatten.AboveExponent
