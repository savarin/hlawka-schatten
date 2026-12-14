/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Comparison.LargePairBase

/-! # The shrinking vertex coordinate and increasing large-pair denominator

These are actual derivatives on 0<T<1, without derivative hypotheses.
The final logarithmic denominator identity retains the original guard d>0.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent

noncomputable def largePairV (p r T : ℝ) : ℝ := largePairB p T * r / T

noncomputable def largePairD (p r κ T : ℝ) : ℝ := 1 - κ * largePairV p r T

noncomputable def largePairL (p r κ T : ℝ) : ℝ :=
  κ * r / (T * largePairB p T ^ (p - 1) * largePairD p r κ T)

theorem hasDerivAt_largePairV {p r T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    HasDerivAt (largePairV p r)
      (-(1 + T ^ p / (1 - T ^ p)) * largePairV p r T / T) T := by
  have hb := hasDerivAt_largePairB hp hT hT1
  have hrel := largePairB_log_derivative hp hT hT1
  rw [hb.deriv] at hrel
  have hh := (hb.mul_const r).div (hasDerivAt_id T) hT.ne'
  convert! hh using 1
  dsimp [largePairV]
  field_simp [hT.ne']
  rw [show (1 - p) / p = 1 / p - 1 by field_simp [hp.ne']]
  nlinarith only [congrArg (fun z : ℝ => r * z) hrel]

theorem hasDerivAt_largePairD {p r κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    HasDerivAt (largePairD p r κ)
      ((1 + T ^ p / (1 - T ^ p)) * κ * largePairV p r T / T) T := by
  have hh := (hasDerivAt_const T (1 : ℝ)).sub
    ((hasDerivAt_largePairV (r := r) hp hT hT1).const_mul κ)
  convert! hh using 1 <;> (try dsimp [largePairD]) <;> ring

theorem largePairD_log_derivative {p r κ T : ℝ}
    (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) (hd : 0 < largePairD p r κ T) :
    T * deriv (largePairD p r κ) T / largePairD p r κ T = largePairL p r κ T := by
  have hb := largePairB_pos hp hT hT1
  have hpB := largePairB_rpow hp hT hT1
  have hbpred : largePairB p T ^ (p - 1) * largePairB p T = 1 - T ^ p := by
    rw [← Real.rpow_add_one hb.ne']
    convert! hpB using 1 <;> congr 1 <;> ring
  have hbpow : 0 < largePairB p T ^ (p - 1) := Real.rpow_pos_of_pos hb _
  rw [(hasDerivAt_largePairD hp hT hT1).deriv]
  unfold largePairL largePairV
  have hbase : 1 - T ^ p ≠ 0 := by rw [← hbpred]; exact mul_ne_zero hbpow.ne' hb.ne'
  field_simp [hT.ne', hd.ne', hbase, hbpow.ne']
  nlinarith only [congrArg (fun z : ℝ => κ * r * z) hbpred]

end HlawkaSchatten.AboveExponent
