module

public import HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
public import HlawkaSchatten.AboveExponent.Checks.VaryingExponent
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! The original endpoint-point exponent rounding, sign splitting and inverse guards. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval HalfPowerTrace

structure FixedPowerWitness where
  lowerNumerator : ℕ
  lowerInteger : ℕ
  lowerTrace : List (Bool × RatBounds)
  lowerResult : RatBounds
  upperNumerator : ℕ
  upperInteger : ℕ
  upperTrace : List (Bool × RatBounds)
  upperResult : RatBounds

def enclosureCheck (I J : RatBounds) : Bool :=
  validCheck J && decide (J.lo ≤ I.lo ∧ I.hi ≤ J.hi)

def fixedPowerOutput (x : ℚ) (W : FixedPowerWitness) : RatBounds :=
  if x ≤ 1 then ⟨W.upperResult.lo, W.lowerResult.hi⟩
    else ⟨W.lowerResult.lo, W.upperResult.hi⟩

def dyadicEndpointCheck (x : ℚ) (m h : ℕ) (ts : List (Bool × RatBounds)) (R : RatBounds) : Bool :=
  (validCheck R && decide (0 ≤ x)) &&
  (if m = 0 ∨ x = 1 then decide (ts = [] ∧ h = 0 ∧ R = RatBounds.point 1) else
    if x = 0 then decide (ts = [] ∧ h = 0 ∧ R = RatBounds.point 0) else
      (traceCheck (RatBounds.point x) (RatBounds.point 1) ts &&
        enclosureCheck (dyadicOutput (RatBounds.point x) h ts) R) &&
      decide (h ≤ 16 ∧ ts.length = 40 ∧ m = h * 2 ^ 40 + bitValue (ts.map Prod.fst)))

def fixedPowerCheck (x q : ℚ) (W : FixedPowerWitness) : Bool :=
  (dyadicEndpointCheck x W.lowerNumerator W.lowerInteger W.lowerTrace W.lowerResult &&
    dyadicEndpointCheck x W.upperNumerator W.upperInteger W.upperTrace W.upperResult) &&
  decide (0 ≤ q ∧ (W.lowerNumerator : ℚ) / (2 : ℚ) ^ 40 ≤ q ∧
    q < ((W.lowerNumerator : ℚ) + 1) / (2 : ℚ) ^ 40 ∧
    q ≤ (W.upperNumerator : ℚ) / (2 : ℚ) ^ 40 ∧
    (if W.upperNumerator = 0 then q = 0 else
      ((W.upperNumerator : ℚ) - 1) / (2 : ℚ) ^ 40 < q))

def lowerEndpointExponent (X Q : RatBounds) : ℚ :=
  if X.lo ≤ 1 then Q.hi else Q.lo

def upperEndpointExponent (X Q : RatBounds) : ℚ :=
  if X.hi ≤ 1 then Q.lo else Q.hi

def positivePowerOutput (X Q : RatBounds) (P : FixedPowerWitness × FixedPowerWitness) : RatBounds :=
  ⟨(fixedPowerOutput X.lo P.1).lo, (fixedPowerOutput X.hi P.2).hi⟩

def positivePowerCheck (X Q : RatBounds) (P : FixedPowerWitness × FixedPowerWitness) : Bool :=
  (validCheck X && validCheck Q && decide (0 ≤ X.lo ∧ 0 ≤ Q.lo)) &&
  (fixedPowerCheck X.lo (lowerEndpointExponent X Q) P.1 &&
    fixedPowerCheck X.hi (upperEndpointExponent X Q) P.2)

def signedPowerOutput (X Q : RatBounds)
    (P N : FixedPowerWitness × FixedPowerWitness) : RatBounds :=
  if 0 ≤ Q.lo then positivePowerOutput X Q P else
    if Q.hi ≤ 0 then positiveInverse (positivePowerOutput X (negate Q) N) else
      RationalPower.joined (positivePowerOutput X ⟨0, Q.hi⟩ P)
        (positiveInverse (positivePowerOutput X ⟨0, -Q.lo⟩ N))

def signedPowerCheck (X Q : RatBounds)
    (P N : FixedPowerWitness × FixedPowerWitness) : Bool :=
  (validCheck X && validCheck Q) &&
  (if 0 ≤ Q.lo then positivePowerCheck X Q P else
    decide (0 < X.lo) &&
    (if Q.hi ≤ 0 then
      positivePowerCheck X (negate Q) N &&
        decide (0 < (positivePowerOutput X (negate Q) N).lo)
    else
      (positivePowerCheck X ⟨0, Q.hi⟩ P && positivePowerCheck X ⟨0, -Q.lo⟩ N) &&
        decide (0 < (positivePowerOutput X ⟨0, -Q.lo⟩ N).lo)))

theorem enclosureCheck_sound {I J : RatBounds} (h : enclosureCheck I J = true)
    {x : ℝ} (hx : Contains I x) : Valid J ∧ Contains J x := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hv, hd⟩
  rcases of_decide_eq_true hd with ⟨hlo, hhi⟩
  refine ⟨(validCheck_eq_true J).mp hv, ?_, ?_⟩
  · exact (show (J.lo : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast hlo).trans hx.1
  · exact hx.2.trans (show (I.hi : ℝ) ≤ (J.hi : ℝ) by exact_mod_cast hhi)

theorem dyadic_rounding_bounds (S q ml mh k : ℕ) (hS : 0 < S)
    (hlo : ml * S ≤ q * 2 ^ k) (hhi : q * 2 ^ k ≤ mh * S) :
    (ml : ℚ) / (2 : ℚ) ^ k ≤ (q : ℚ) / (S : ℚ) ∧
      (q : ℚ) / (S : ℚ) ≤ (mh : ℚ) / (2 : ℚ) ^ k := by
  have hS' : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  constructor
  · apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ k) hS').mpr
    exact_mod_cast hlo
  · apply (div_le_div_iff₀ hS' (by positivity : (0 : ℚ) < 2 ^ k)).mpr
    exact_mod_cast hhi

theorem dyadicEndpointCheck_sound {x : ℚ} {m h : ℕ} {ts : List (Bool × RatBounds)} {R : RatBounds}
    (hc : dyadicEndpointCheck x m h ts R = true) :
    Valid R ∧ Contains R ((x : ℝ) ^ ((m : ℝ) / (2 : ℝ) ^ 40)) := by
  rcases Bool.and_eq_true_iff.mp hc with ⟨_hbase, hb⟩
  by_cases hone : m = 0 ∨ x = 1
  · rw [ite_eq_left hone] at hb
    rcases of_decide_eq_true hb with ⟨_ht, _hh, rfl⟩
    refine ⟨valid_point 1, ?_⟩
    rcases hone with hm | hx1
    · simp [hm, Contains, RatBounds.point]
    · simp [hx1, Contains, RatBounds.point]
  · rw [ite_eq_right hone] at hb
    by_cases hx0 : x = 0
    · rw [ite_eq_left hx0] at hb
      rcases of_decide_eq_true hb with ⟨_ht, _hh, rfl⟩
      have hm : m ≠ 0 := fun hm => hone (Or.inl hm)
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have he : (m : ℝ) / (2 : ℝ) ^ 40 ≠ 0 := (div_pos hmpos (by positivity)).ne'
      refine ⟨valid_point 0, ?_⟩
      simp [hx0, Real.zero_rpow he, Contains, RatBounds.point]
    · rw [ite_eq_right hx0] at hb
      rcases Bool.and_eq_true_iff.mp hb with ⟨hf, hd⟩
      rcases Bool.and_eq_true_iff.mp hf with ⟨ht, ho⟩
      rcases of_decide_eq_true hd with ⟨_hh, hlen, henc⟩
      have hx : Contains (RatBounds.point x) (x : ℝ) := by simp [Contains, RatBounds.point]
      have hs := dyadicOutput_sound h ht hx
      have he := dyadicExponent_eq_quotient h m 40 ts hlen henc
      rw [he] at hs
      exact enclosureCheck_sound ho hs.2

theorem fixedPowerCheck_exponents {x q : ℚ} {W : FixedPowerWitness}
    (h : fixedPowerCheck x q W = true) :
    0 ≤ x ∧ 0 ≤ q ∧ (W.lowerNumerator : ℚ) / (2 : ℚ) ^ 40 ≤ q ∧
      q ≤ (W.upperNumerator : ℚ) / (2 : ℚ) ^ 40 := by
  rcases Bool.and_eq_true_iff.mp h with ⟨he, hd⟩
  have hleft := (Bool.and_eq_true_iff.mp he).1
  have hx : 0 ≤ x := of_decide_eq_true ((Bool.and_eq_true_iff.mp
    ((Bool.and_eq_true_iff.mp hleft).1)).2)
  rcases of_decide_eq_true hd with ⟨hq, hlo, _hfloor, hhi, _hceil⟩
  exact ⟨hx, hq, hlo, hhi⟩

theorem fixedPowerCheck_sound {x q : ℚ} {W : FixedPowerWitness}
    (h : fixedPowerCheck x q W = true) :
    Valid (fixedPowerOutput x W) ∧ Contains (fixedPowerOutput x W) ((x : ℝ) ^ (q : ℝ)) := by
  have hd := fixedPowerCheck_exponents h
  have hpair := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).1)
  have hL := dyadicEndpointCheck_sound hpair.1
  have hU := dyadicEndpointCheck_sound hpair.2
  have hx₀ : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hd.1
  have ha : (0 : ℝ) ≤ (W.lowerNumerator : ℝ) / (2 : ℝ) ^ 40 := by positivity
  have hlow : (W.lowerNumerator : ℝ) / (2 : ℝ) ^ 40 ≤ (q : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_mono (K := ℝ) hd.2.2.1)
  have hhigh : (q : ℝ) ≤ (W.upperNumerator : ℝ) / (2 : ℝ) ^ 40 := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_mono (K := ℝ) hd.2.2.2)
  have hp := RationalPower.rpow_exponent_bounds hx₀ ha hlow hhigh
  have hc : Contains (fixedPowerOutput x W) ((x : ℝ) ^ (q : ℝ)) := by
    by_cases hx1 : x ≤ 1
    · have hr : (x : ℝ) ≤ 1 := by exact_mod_cast hx1
      simp only [ite_eq_left hr] at hp
      rw [fixedPowerOutput, ite_eq_left hx1]
      exact ⟨hU.2.1.trans hp.1, hp.2.trans hL.2.2⟩
    · have hr : ¬ (x : ℝ) ≤ 1 := by exact_mod_cast hx1
      simp only [ite_eq_right hr] at hp
      rw [fixedPowerOutput, ite_eq_right hx1]
      exact ⟨hL.2.1.trans hp.1, hp.2.trans hU.2.2⟩
  exact ⟨valid_of_contains hc, hc⟩

private theorem positivePowerCheck_domains {X Q : RatBounds}
    {P : FixedPowerWitness × FixedPowerWitness} (h : positivePowerCheck X Q P = true) :
    Valid X ∧ Valid Q ∧ 0 ≤ X.lo ∧ 0 ≤ Q.lo := by
  have hd := (Bool.and_eq_true_iff.mp h).1
  simp only [Bool.and_eq_true_iff, validCheck_eq_true, decide_eq_true_eq] at hd
  exact ⟨hd.1.1, hd.1.2, hd.2.1, hd.2.2⟩

private theorem contains_joined_left {A B : RatBounds} {x : ℝ} (h : Contains A x) :
    Contains (RationalPower.joined A B) x := by
  change ((min A.lo B.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((max A.hi B.hi : ℚ) : ℝ)
  rw [Rat.cast_min, Rat.cast_max]
  exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩

private theorem contains_joined_right {A B : RatBounds} {x : ℝ} (h : Contains B x) :
    Contains (RationalPower.joined A B) x := by
  change ((min A.lo B.lo : ℚ) : ℝ) ≤ x ∧ x ≤ ((max A.hi B.hi : ℚ) : ℝ)
  rw [Rat.cast_min, Rat.cast_max]
  exact ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩

theorem positivePowerCheck_sound {X Q : RatBounds} {P : FixedPowerWitness × FixedPowerWitness}
    (h : positivePowerCheck X Q P = true) {x q : ℝ} (hx : Contains X x) (hq : Contains Q q) :
    Valid (positivePowerOutput X Q P) ∧ Contains (positivePowerOutput X Q P) (x ^ q) := by
  have hd := positivePowerCheck_domains h
  have hp := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).2)
  have hL := fixedPowerCheck_sound hp.1
  have hU := fixedPowerCheck_sound hp.2
  have hXlo : (0 : ℝ) ≤ (X.lo : ℝ) := by exact_mod_cast hd.2.2.1
  have hx₀ : 0 ≤ x := hXlo.trans hx.1
  have hQlo : (0 : ℝ) ≤ (Q.lo : ℝ) := by exact_mod_cast hd.2.2.2
  have hq₀ : 0 ≤ q := hQlo.trans hq.1
  have hXhi : (0 : ℝ) ≤ (X.hi : ℝ) := hx₀.trans hx.2
  have hlow := RationalPower.rpow_exponent_bounds hXlo hQlo hq.1 hq.2
  have hhigh := RationalPower.rpow_exponent_bounds hXhi hQlo hq.1 hq.2
  have hl : (X.lo : ℝ) ^ (lowerEndpointExponent X Q : ℝ) ≤ (X.lo : ℝ) ^ q := by
    by_cases h1 : X.lo ≤ 1
    · have hr : (X.lo : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa only [lowerEndpointExponent, ite_eq_left h1, ite_eq_left hr] using hlow.1
    · have hr : ¬ (X.lo : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa only [lowerEndpointExponent, ite_eq_right h1, ite_eq_right hr] using hlow.1
  have hu : (X.hi : ℝ) ^ q ≤ (X.hi : ℝ) ^ (upperEndpointExponent X Q : ℝ) := by
    by_cases h1 : X.hi ≤ 1
    · have hr : (X.hi : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa only [upperEndpointExponent, ite_eq_left h1, ite_eq_left hr] using hhigh.2
    · have hr : ¬ (X.hi : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa only [upperEndpointExponent, ite_eq_right h1, ite_eq_right hr] using hhigh.2
  have hc : Contains (positivePowerOutput X Q P) (x ^ q) :=
    ⟨hL.2.1.trans (hl.trans (Real.rpow_le_rpow hXlo hx.1 hq₀)),
      (Real.rpow_le_rpow hx₀ hx.2 hq₀).trans (hu.trans hU.2.2)⟩
  exact ⟨valid_of_contains hc, hc⟩

theorem signedPowerCheck_sound {X Q : RatBounds} {P N : FixedPowerWitness × FixedPowerWitness}
    (h : signedPowerCheck X Q P N = true) {x q : ℝ} (hx : Contains X x) (hq : Contains Q q) :
    Valid (signedPowerOutput X Q P N) ∧ Contains (signedPowerOutput X Q P N) (x ^ q) := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hbase, hb⟩
  have hQ : Valid Q := (validCheck_eq_true Q).mp ((Bool.and_eq_true_iff.mp hbase).2)
  by_cases hp : 0 ≤ Q.lo
  · rw [ite_eq_left hp] at hb
    simpa only [signedPowerOutput, ite_eq_left hp] using positivePowerCheck_sound hb hx hq
  · rw [ite_eq_right hp] at hb
    rcases Bool.and_eq_true_iff.mp hb with ⟨hX, hc⟩
    have hxpos : 0 < x :=
      (show (0 : ℝ) < (X.lo : ℝ) by exact_mod_cast of_decide_eq_true hX).trans_le hx.1
    by_cases hn : Q.hi ≤ 0
    · rw [ite_eq_left hn] at hc
      rcases Bool.and_eq_true_iff.mp hc with ⟨hN, hpos⟩
      have hneg := positivePowerCheck_sound hN hx (contains_negate hQ hq)
      have hi := contains_positiveInverse hneg.1 (of_decide_eq_true hpos) hneg.2
      have hmem : Contains (signedPowerOutput X Q P N) (x ^ q) := by
        rw [signedPowerOutput, ite_eq_right hp, ite_eq_left hn]
        simpa only [Real.rpow_neg hxpos.le, one_div, inv_inv] using hi.2
      exact ⟨valid_of_contains hmem, hmem⟩
    · rw [ite_eq_right hn] at hc
      rcases Bool.and_eq_true_iff.mp hc with ⟨hpair, hpos⟩
      rcases Bool.and_eq_true_iff.mp hpair with ⟨hP, hN⟩
      have hmem : Contains (signedPowerOutput X Q P N) (x ^ q) := by
        rw [signedPowerOutput, ite_eq_right hp, ite_eq_right hn]
        by_cases hqpos : 0 ≤ q
        · have hqP : Contains (⟨0, Q.hi⟩ : RatBounds) q := by
            exact ⟨by simpa only [Rat.cast_zero] using hqpos, hq.2⟩
          exact contains_joined_left (positivePowerCheck_sound hP hx hqP).2
        · have hqN : Contains (⟨0, -Q.lo⟩ : RatBounds) (-q) := by
            constructor
            · simpa only [Rat.cast_zero] using (show (0 : ℝ) ≤ -q by linarith only [hqpos])
            · change -q ≤ ((-Q.lo : ℚ) : ℝ)
              push_cast
              linarith only [hq.1]
          have hneg := positivePowerCheck_sound hN hx hqN
          have hi := contains_positiveInverse hneg.1 (of_decide_eq_true hpos) hneg.2
          apply contains_joined_right
          simpa only [Real.rpow_neg hxpos.le, one_div, inv_inv] using hi.2
      exact ⟨valid_of_contains hmem, hmem⟩

end HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
