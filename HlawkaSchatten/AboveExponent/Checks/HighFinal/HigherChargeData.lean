/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.Powers

/-!
# Original seven charge powers and six symmetric-gap endpoint comparisons

All endpoints, bounds and exponents are the original high one-T rows.
Only exact integer comparisons propose these rational fences; the kernel pays them.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower

structure ChargeUpper where
  x : ℚ
  q : ℚ
  L : ℚ

structure ChargeGap where
  x : ℚ
  q : ℚ
  D : ℚ
  high : RatBounds
  low : RatBounds

def chargeUppers : List ChargeUpper := [
  ⟨(229 / 250), (76 / 51), (439 / 500)⟩,
  ⟨(181 / 200), (31 / 21), (867 / 1000)⟩,
  ⟨(1777 / 2000), (16 / 11), (849 / 1000)⟩,
  ⟨(8627 / 10000), (17 / 12), (8113 / 10000)⟩,
  ⟨(811 / 1000), (18 / 13), (3 / 4)⟩,
  ⟨(383 / 500), (19 / 14), (7 / 10)⟩,
  ⟨(723 / 1000), (17 / 13), (7 / 10)⟩]

def chargeGaps : List ChargeGap := [
  ⟨(229 / 250), (76 / 51), (51 / 10000), ⟨(1127717 / 1000000), (563859 / 500000)⟩, ⟨(438719 / 500000), (877439 / 1000000)⟩⟩,
  ⟨(181 / 200), (31 / 21), (3 / 500), ⟨(1143359 / 1000000), (3573 / 3125)⟩, ⟨(215747 / 250000), (862989 / 1000000)⟩⟩,
  ⟨(1777 / 2000), (16 / 11), (39 / 5000), ⟨(1166211 / 1000000), (291553 / 250000)⟩, ⟨(168403 / 200000), (26313 / 31250)⟩⟩,
  ⟨(8627 / 10000), (17 / 12), (11 / 1000), ⟨(1199931 / 1000000), (299983 / 250000)⟩, ⟨(202803 / 250000), (811213 / 1000000)⟩⟩,
  ⟨(811 / 1000), (18 / 13), (19 / 1000), ⟨(63543 / 50000), (1270861 / 1000000)⟩, ⟨(748219 / 1000000), (37411 / 50000)⟩⟩,
  ⟨(383 / 500), (17 / 13), (11 / 500), ⟨(1316473 / 1000000), (658237 / 500000)⟩, ⟨(352839 / 500000), (705679 / 1000000)⟩⟩]

def chargeUpperCheck (R : ChargeUpper) : Bool :=
  decide (0 ≤ R.x ∧ R.x ≤ 1 ∧ 1 ≤ R.q) &&
    rootFence (RatBounds.point R.x) R.q.num.natAbs R.q.den 0 R.L

def chargeGapCheck (R : ChargeGap) : Bool :=
  (decide (0 ≤ R.x ∧ R.x ≤ 1 ∧ 1 ≤ R.q ∧ 2 + R.D ≤ R.high.lo + R.low.lo) &&
    rootFence (RatBounds.point (2 - R.x)) R.q.num.natAbs R.q.den R.high.lo R.high.hi) &&
    rootFence (RatBounds.point R.x) R.q.num.natAbs R.q.den R.low.lo R.low.hi

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_charge_upper_checks : chargeUppers.all chargeUpperCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_charge_gap_checks : chargeGaps.all chargeGapCheck = true := by decide +kernel

theorem charge_endpoint_counts : chargeUppers.length = 7 ∧ chargeGaps.length = 6 := by decide +kernel

end HlawkaSchatten.AboveExponent.Checks.HighFinal
