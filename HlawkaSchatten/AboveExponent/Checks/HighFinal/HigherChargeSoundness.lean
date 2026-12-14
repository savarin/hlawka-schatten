/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherChargeData
public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherSupportCells
public import HlawkaSchatten.AboveExponent.Reduction.TrialCurveHighBounds
public import HlawkaSchatten.AboveExponent.Calculus.SymmetricPowerSum

/-!
# Real meaning of the original charge comparisons

Each fixed comparison is consumed from its exact kernel proof. The
physical exponent direction and the original last-row split are explicit.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower

def chargeUpperAt (index : Fin 7) : ChargeUpper := chargeUppers[index.val]'(by exact index.isLt)
def chargeGapAt (row : Fin 6) : ChargeGap := chargeGaps[row.val]'(by exact row.isLt)

/-- Each original fixed charge upper has its actual real-power meaning. -/
theorem charge_upper_endpoint (index : Fin 7) :
    let R := chargeUpperAt index
    (R.x : ℝ) ^ (R.q : ℝ) ≤ (R.L : ℝ) := by
  let R := chargeUpperAt index
  have hm : R ∈ chargeUppers := by fin_cases index <;> simp [R, chargeUpperAt, chargeUppers]
  have hc := (List.all_eq_true.mp all_charge_upper_checks) R hm
  rcases Bool.and_eq_true_iff.mp hc with ⟨hg, hf⟩
  have hd : 0 ≤ R.x ∧ R.x ≤ 1 ∧ 1 ≤ R.q := of_decide_eq_true hg
  exact (rootFence_nonnegative_rat_sound (zero_le_one.trans hd.2.2) hf
    (show Contains (RatBounds.point R.x) (R.x : ℝ) from ⟨le_rfl, le_rfl⟩)).2

/-- Each original fixed symmetric-gap lower has its actual real-power meaning. -/
theorem charge_gap_endpoint (row : Fin 6) :
    let R := chargeGapAt row
    (R.D : ℝ) ≤ (2 - (R.x : ℝ)) ^ (R.q : ℝ) + (R.x : ℝ) ^ (R.q : ℝ) - 2 := by
  let R := chargeGapAt row
  have hm : R ∈ chargeGaps := by fin_cases row <;> simp [R, chargeGapAt, chargeGaps]
  have hc := (List.all_eq_true.mp all_charge_gap_checks) R hm
  rcases Bool.and_eq_true_iff.mp hc with ⟨hfirst, hlow⟩
  rcases Bool.and_eq_true_iff.mp hfirst with ⟨hg, hhigh⟩
  have hd : 0 ≤ R.x ∧ R.x ≤ 1 ∧ 1 ≤ R.q ∧ 2 + R.D ≤ R.high.lo + R.low.lo :=
    of_decide_eq_true hg
  have hq : 0 ≤ R.q := zero_le_one.trans hd.2.2.1
  have ha := (rootFence_nonnegative_rat_sound hq hhigh
    (show Contains (RatBounds.point (2 - R.x)) ((2 - R.x : ℚ) : ℝ) from ⟨le_rfl, le_rfl⟩)).1
  have hb := (rootFence_nonnegative_rat_sound hq hlow
    (show Contains (RatBounds.point R.x) (R.x : ℝ) from ⟨le_rfl, le_rfl⟩)).1
  have hsum : (2 : ℝ) + (R.D : ℝ) ≤ (R.high.lo : ℝ) + (R.low.lo : ℝ) := by
    exact_mod_cast hd.2.2.2
  push_cast at ha
  dsimp only
  linarith only [ha, hb, hsum]

/-- The six original endpoint gaps are expressed in their actual table parameters. -/
theorem charge_gap_row (row : Fin 6) :
    let P := parameterAt row
    let E := (oneTHighReciprocal row : ℝ)
    (P.D : ℝ) ≤ (2 - E) ^ (1 + 1 / (P.U : ℝ)) + E ^ (1 + 1 / (P.U : ℝ)) - 2 := by
  have h := charge_gap_endpoint row
  convert! h using 1; fin_cases row <;>
    norm_num [chargeGapAt, chargeGaps, parameterAt, parameters, oneTHighReciprocal]

/-- The first five original charge uppers are expressed in their actual table parameters. -/
theorem charge_upper_row (row : Fin 6) (hrow : row.val < 5) :
    let P := parameterAt row
    (oneTHighReciprocal row : ℝ) ^ (1 + 1 / (P.U : ℝ)) ≤ (P.L : ℝ) := by
  have h := charge_upper_endpoint (⟨row.val, by omega⟩ : Fin 7)
  fin_cases row <;> norm_num at hrow
  all_goals
    convert! h using 1 <;>
      norm_num [chargeUpperAt, chargeUppers, parameterAt, parameters, oneTHighReciprocal]

/-- Both original last-row power comparisons retain the s=14/5 division. -/
theorem charge_upper_tail :
    (383 / 500 : ℝ) ^ (1 + 1 / (14 / 5 : ℝ)) ≤ (7 / 10 : ℝ) ∧
    (723 / 1000 : ℝ) ^ (1 + 1 / (13 / 4 : ℝ)) ≤ (7 / 10 : ℝ) := by
  constructor
  · convert! charge_upper_endpoint 5 using 1 <;> norm_num [chargeUpperAt, chargeUppers]
  · convert! charge_upper_endpoint 6 using 1 <;> norm_num [chargeUpperAt, chargeUppers]

/-- The actual same-base power is below a fixed endpoint power, including zero bases. -/
theorem charge_power_le_endpoint {s U ell E : ℝ} (hs : 0 < s) (hsU : s ≤ U)
    (hell : 0 ≤ ell) (hellE : ell ≤ E) (hE : E ≤ 1) :
    ell ^ (1 + 1 / s) ≤ E ^ (1 + 1 / U) := by
  have hU : 0 < U := hs.trans_le hsU
  have hq : 0 ≤ 1 + 1 / s := by positivity
  have hqU : 0 ≤ 1 + 1 / U := by positivity
  have hbase := Real.rpow_le_rpow hell hellE hq
  have hinv := one_div_le_one_div_of_le hs hsU
  have hqorder : 1 + 1 / U ≤ 1 + 1 / s := by linarith only [hinv]
  have he := Real.rpow_le_rpow_of_exponent_ge' (hell.trans hellE) hE hqU hqorder
  exact hbase.trans he

/-- The actual angular gap dominates its fixed original endpoint gap on the whole exponent slab. -/
theorem charge_gap_ge_endpoint {s U ell E : ℝ} (hs : 0 < s) (hsU : s ≤ U)
    (hell : ell ∈ Set.Icc (0 : ℝ) 1) (hellE : ell ≤ E) (hE : E ≤ 1) :
    (2 - E) ^ (1 + 1 / U) + E ^ (1 + 1 / U) - 2 ≤
      (2 - ell) ^ (1 + 1 / s) + ell ^ (1 + 1 / s) - 2 := by
  have hU : 0 < U := hs.trans_le hsU
  have hqU : 1 ≤ 1 + 1 / U := le_add_of_nonneg_right (one_div_pos.mpr hU).le
  have hbase := symmetric_power_sum_antitone hqU hell ⟨hellE, hE⟩
  have hinv := one_div_le_one_div_of_le hs hsU
  have hqorder : 1 + 1 / U ≤ 1 + 1 / s := by linarith only [hinv]
  have he := symmetric_power_sum_mono_exponent hqU hqorder hell
  linarith only [hbase, he]

end HlawkaSchatten.AboveExponent.Checks.HighFinal
