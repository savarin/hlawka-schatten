module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Exact LSB half-root trace semantics. Every finite trace check remains a kernel obligation. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace

open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval

def bitValue : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitValue bs

def traceFinish (I : RatBounds) : List (Bool × RatBounds) → RatBounds
  | [] => I
  | (_, J) :: ts => traceFinish J ts

def traceCheck (X I : RatBounds) : List (Bool × RatBounds) → Bool
  | [] => validCheck X && validCheck I && decide (0 ≤ X.lo ∧ 0 ≤ I.lo)
  | (b, J) :: ts =>
      (validCheck X && validCheck I && decide (0 ≤ X.lo ∧ 0 ≤ I.lo)) &&
      (RationalPower.rootFence (if b then I.mul X else I) 1 2 J.lo J.hi &&
        traceCheck X J ts)

noncomputable def traceReal (x z : ℝ) : List (Bool × RatBounds) → ℝ
  | [] => z
  | (b, _) :: ts => traceReal x ((z * (if b then x else 1)) ^ (1 / 2 : ℝ)) ts

def natPowerBounds (X : RatBounds) : ℕ → RatBounds
  | 0 => RatBounds.point 1
  | n + 1 => (natPowerBounds X n).mul X

def dyadicExponent (h : ℕ) (ts : List (Bool × RatBounds)) : ℚ :=
  (h : ℚ) + (bitValue (ts.map Prod.fst) : ℚ) / (2 : ℚ) ^ ts.length

def dyadicOutput (X : RatBounds) (h : ℕ) (ts : List (Bool × RatBounds)) : RatBounds :=
  (natPowerBounds X h).mul (traceFinish (RatBounds.point 1) ts)

private theorem traceCheck_domains {X I : RatBounds} {ts : List (Bool × RatBounds)}
    (h : traceCheck X I ts = true) : Valid X ∧ Valid I ∧ 0 ≤ X.lo ∧ 0 ≤ I.lo := by
  cases ts with
  | nil =>
      simp only [traceCheck, Bool.and_eq_true_iff, validCheck_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  | cons s ts =>
      rcases s with ⟨b, J⟩
      simp only [traceCheck, Bool.and_eq_true_iff, validCheck_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2⟩

theorem traceCheck_valid {X I : RatBounds} {ts : List (Bool × RatBounds)}
    (h : traceCheck X I ts = true) :
    Valid X ∧ Valid I ∧ Valid (traceFinish I ts) ∧ 0 ≤ (traceFinish I ts).lo := by
  induction ts generalizing I with
  | nil =>
      have hd := traceCheck_domains h
      exact ⟨hd.1, hd.2.1, hd.2.1, hd.2.2.2⟩
  | cons s ts ih =>
      rcases s with ⟨b, J⟩
      have hd := traceCheck_domains h
      have ht : traceCheck X J ts = true :=
        (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).2)).2
      have hr := ih ht
      exact ⟨hd.1, hd.2.1, hr.2.2.1, hr.2.2.2⟩

theorem traceCheck_sound {X I : RatBounds} {ts : List (Bool × RatBounds)}
    (h : traceCheck X I ts = true) {x z : ℝ} (hx : Contains X x) (hz : Contains I z) :
    Contains (traceFinish I ts) (traceReal x z ts) := by
  induction ts generalizing I z with
  | nil => exact hz
  | cons s ts ih =>
      rcases s with ⟨b, J⟩
      have hd := traceCheck_domains h
      have hpair := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).2)
      have hmul : Contains (if b then I.mul X else I) (z * (if b then x else 1)) := by
        cases b with
        | false => simpa using hz
        | true => exact contains_mul hd.2.1 hd.1 hz hx
      have hroot : Contains J ((z * (if b then x else 1)) ^ (1 / 2 : ℝ)) := by
        simpa only [Nat.cast_one, Nat.cast_ofNat] using
          RationalPower.rootFence_sound hpair.1 hmul
      exact ih hpair.2 hroot

private theorem traceReal_rpow {x : ℝ} (hx : 0 ≤ x) (ts : List (Bool × RatBounds))
    (q : ℝ) (hq : 0 ≤ q) :
    traceReal x (x ^ q) ts =
      x ^ ((q + (bitValue (ts.map Prod.fst) : ℝ)) / (2 : ℝ) ^ ts.length) := by
  induction ts generalizing q with
  | nil => simp [traceReal, bitValue]
  | cons s ts ih =>
      rcases s with ⟨b, J⟩
      let bq : ℝ := if b then 1 else 0
      have hbq : 0 ≤ bq := by cases b <;> norm_num [bq]
      have hbit : (if b then x else 1) = x ^ bq := by cases b <;> simp [bq]
      have hstep : (x ^ q * (if b then x else 1)) ^ (1 / 2 : ℝ) =
          x ^ ((q + bq) / 2) := by
        rw [hbit, ← Real.rpow_add_of_nonneg hx hq hbq, ← Real.rpow_mul hx]
        congr 1
        ring
      simp only [traceReal]
      rw [hstep, ih _ (div_nonneg (add_nonneg hq hbq) (by norm_num))]
      congr 1
      cases b <;>
        simp only [bq, bitValue, List.map_cons, List.length_cons,
          Bool.false_eq_true, ite_false, ite_true, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, pow_succ] <;>
        field_simp <;> ring

theorem traceReal_one_eq {x : ℝ} (hx : 0 ≤ x) (ts : List (Bool × RatBounds)) :
    traceReal x 1 ts = x ^ ((bitValue (ts.map Prod.fst) : ℝ) / (2 : ℝ) ^ ts.length) := by
  simpa only [Real.rpow_zero, zero_add] using traceReal_rpow hx ts 0 (by norm_num)

theorem dyadicExponent_eq_quotient (h m n : ℕ) (ts : List (Bool × RatBounds))
    (hlen : ts.length = n) (hencode : m = h * 2 ^ n + bitValue (ts.map Prod.fst)) :
    (dyadicExponent h ts : ℝ) = (m : ℝ) / (2 : ℝ) ^ n := by
  have he : (m : ℝ) = (h : ℝ) * (2 : ℝ) ^ n + (bitValue (ts.map Prod.fst) : ℝ) := by
    exact_mod_cast hencode
  simp only [dyadicExponent, Rat.cast_add, Rat.cast_natCast, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, hlen]
  field_simp
  linarith only [he]

private theorem natPowerBounds_valid {X : RatBounds} (hX : Valid X) (h : ℕ) :
    Valid (natPowerBounds X h) := by
  induction h with
  | zero => exact valid_point 1
  | succ n ih => exact valid_mul ih hX

private theorem natPowerBounds_contains {X : RatBounds} (hX : Valid X) {x : ℝ}
    (hx : Contains X x) (h : ℕ) : Contains (natPowerBounds X h) (x ^ h) := by
  induction h with
  | zero => simp [natPowerBounds, Contains, RatBounds.point]
  | succ n ih =>
      simpa only [natPowerBounds, pow_succ] using
        contains_mul (natPowerBounds_valid hX n) hX ih hx

theorem dyadicOutput_sound {X : RatBounds} (h : ℕ) {ts : List (Bool × RatBounds)}
    (ht : traceCheck X (RatBounds.point 1) ts = true) {x : ℝ} (hx : Contains X x) :
    Valid (dyadicOutput X h ts) ∧ Contains (dyadicOutput X h ts) (x ^ (dyadicExponent h ts : ℝ)) := by
  have hd := traceCheck_domains ht
  have hv := traceCheck_valid ht
  have hx₀ : 0 ≤ x := (show (0 : ℝ) ≤ (X.lo : ℝ) by exact_mod_cast hd.2.2.1).trans hx.1
  have hz : Contains (RatBounds.point 1) (1 : ℝ) := by simp [Contains, RatBounds.point]
  have hf := traceCheck_sound ht hx hz
  rw [traceReal_one_eq hx₀] at hf
  have hn := natPowerBounds_contains hd.1 hx h
  have hm := contains_mul (natPowerBounds_valid hd.1 h) hv.2.2.1 hn hf
  refine ⟨valid_mul (natPowerBounds_valid hd.1 h) hv.2.2.1, ?_⟩
  have he : (dyadicExponent h ts : ℝ) =
      (h : ℝ) + (bitValue (ts.map Prod.fst) : ℝ) / (2 : ℝ) ^ ts.length := by
    simp [dyadicExponent]
  rw [he, Real.rpow_add_of_nonneg hx₀ (Nat.cast_nonneg h)
    (div_nonneg (Nat.cast_nonneg _) (by positivity)), Real.rpow_natCast]
  exact hm

theorem dyadicOutput_inverse_sound {X : RatBounds} (h : ℕ) {ts : List (Bool × RatBounds)}
    (ht : traceCheck X (RatBounds.point 1) ts = true) (hX : 0 < X.lo)
    (hO : 0 < (dyadicOutput X h ts).lo) {x : ℝ} (hx : Contains X x) :
    0 < x ∧ Contains (positiveInverse (dyadicOutput X h ts)) (x ^ (-(dyadicExponent h ts : ℝ))) := by
  have hs := dyadicOutput_sound h ht hx
  have hi := contains_positiveInverse hs.1 hO hs.2
  have hxp : 0 < x := (show (0 : ℝ) < (X.lo : ℝ) by exact_mod_cast hX).trans_le hx.1
  refine ⟨hxp, ?_⟩
  simpa only [Real.rpow_neg hxp.le, one_div] using hi.2

end HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
