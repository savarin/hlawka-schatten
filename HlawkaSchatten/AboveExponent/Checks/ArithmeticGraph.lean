module

public import HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
public import Mathlib.Data.List.Forall2
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Logical arithmetic graph semantics. Finite graph evaluation and its production cost are separate obligations. -/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval VaryingPowerTrace

inductive Operation where
  | input (i : ℕ)
  | rational (q : ℚ)
  | endpoint (i : ℕ) (upper : Bool)
  | copy (i : ℕ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | divide (i j : ℕ)
  | negate (i : ℕ)
  | square (i : ℕ)
  | natPower (i m : ℕ)
  | rootHalf (i : ℕ)
  | realPower (i j : ℕ) (P N : FixedPowerWitness × FixedPowerWitness)
  | maximum (i j : ℕ)
  | minimum (i j : ℕ)

structure Node where
  operation : Operation
  bounds : RatBounds

structure NamedGuard where
  label : Fin 43
  node : ℕ

-- Label order is the EXACT frozen GUARDS-v1.tsv, not an arbitrary strictness supplied by data.
def guardStrict (label : Fin 43) : Bool :=
  ![true /- 4a_H -/,
    false /- 4a_alpha_upper -/,
    true /- 4a_g -/,
    false /- 4a_k_at_most_H -/,
    true /- 4a_m0 -/,
    true /- 4a_selected_k -/,
    false /- 4a_v_at_least_quarter -/,
    true /- 4a_v_below_1 -/,
    true /- 4a_y0 -/,
    false /- 4a_y0_at_most_1 -/,
    true /- 4b_mean_product_margin -/,
    true /- 4b_v_below_1 -/,
    true /- 4b_v_positive -/,
    false /- 5a_small_domain -/,
    true /- 5b_R0_at_Q -/,
    true /- 5b_R0_consumed -/,
    true /- 5b_distance_at_Q -/,
    true /- 5b_distance_consumed -/,
    false /- 5b_first_monotonicity -/,
    true /- 5b_second_denominator -/,
    false /- 5b_second_monotonicity -/,
    false /- C_at_most_1 -/,
    true /- cd -/,
    true /- co -/,
    true /- cw -/,
    true /- cyclic_C -/,
    true /- cyclic_PStar -/,
    true /- cyclic_a -/,
    false /- cyclic_a_at_most_1 -/,
    true /- cyclic_d -/,
    false /- cyclic_d_at_most_1 -/,
    true /- cyclic_gap_denominator -/,
    true /- cyclic_lambdaStar -/,
    true /- cyclic_nStar -/,
    true /- cyclic_u -/,
    false /- cyclic_u_at_most_1 -/,
    true /- final_M -/,
    true /- final_Z -/,
    true /- final_large_absolute_margin -/,
    true /- final_small_absolute_margin -/,
    true /- fixed_exponent_sign_bracket -/,
    false /- tau_above_0.7 -/,
    false /- tau_at_most_1 -/] label

def guardHolds (label : Fin 43) (x : ℝ) : Prop :=
  if guardStrict label then 0 < x else 0 ≤ x

def references : Operation → List ℕ
  | .input _ | .rational _ => []
  | .endpoint i _ | .copy i | .negate i | .square i | .natPower i _ | .rootHalf i => [i]
  | .add i j | .sub i j | .mul i j | .divide i j | .realPower i j _ _ |
      .maximum i j | .minimum i j => [i, j]

def referencesCheck (inputs k : ℕ) (op : Operation) : Bool :=
  (references op).all (fun i => decide (i < k)) &&
    (match op with | .input i => decide (i < inputs) | _ => true)

def readOne {α β : Type} (data : List α) (i : ℕ) (f : α → β) : Option β :=
  (data[i]?).map f

def readTwo {α β : Type} (data : List α) (i j : ℕ) (f : α → α → β) : Option β := do
  let a ← data[i]?
  let b ← data[j]?
  pure (f a b)

def natImage (I : RatBounds) (n : ℕ) : RatBounds :=
  if n = 0 then RatBounds.point 1 else
    if n % 2 = 0 then
      ⟨if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else min (I.lo ^ n) (I.hi ^ n),
        max (I.lo ^ n) (I.hi ^ n)⟩
    else ⟨I.lo ^ n, I.hi ^ n⟩

def maximumBounds (I J : RatBounds) : RatBounds := ⟨max I.lo J.lo, max I.hi J.hi⟩
def minimumBounds (I J : RatBounds) : RatBounds := ⟨min I.lo J.lo, min I.hi J.hi⟩

def primitiveBounds (inputs «prefix» : List RatBounds) (op : Operation)
    (candidate : RatBounds) : Option RatBounds :=
  match op with
  | .input i => inputs[i]?
  | .rational q => some (RatBounds.point q)
  | .endpoint i upper => readOne «prefix» i (fun I => RatBounds.point (if upper then I.hi else I.lo))
  | .copy i => «prefix»[i]?
  | .add i j => readTwo «prefix» i j RatBounds.add
  | .sub i j => readTwo «prefix» i j RatBounds.sub
  | .mul i j => readTwo «prefix» i j RatBounds.mul
  | .divide i j => do
      let I ← «prefix»[i]?
      let J ← «prefix»[j]?
      if 0 < J.lo then some (positiveDivide I J) else none
  | .negate i => readOne «prefix» i negate
  | .square i => readOne «prefix» i (fun I => natImage I 2)
  | .natPower i m => if m ≤ 16 then readOne «prefix» i (fun I => natImage I m) else none
  | .rootHalf i => do
      let I ← «prefix»[i]?
      if RationalPower.rootFence I 1 2 candidate.lo candidate.hi then some candidate else none
  | .realPower i j P N => do
      let I ← «prefix»[i]?
      let Q ← «prefix»[j]?
      if signedPowerCheck I Q P N then some (signedPowerOutput I Q P N) else none
  | .maximum i j => readTwo «prefix» i j maximumBounds
  | .minimum i j => readTwo «prefix» i j minimumBounds

def nodeCheck (inputs «prefix» : List RatBounds) (node : Node) : Bool :=
  referencesCheck inputs.length «prefix».length node.operation &&
    (match primitiveBounds inputs «prefix» node.operation node.bounds with
    | none => false
    | some raw => enclosureCheck raw node.bounds)

def checkFrom (inputs «prefix» : List RatBounds) : List Node → Bool
  | [] => true
  | node :: ns => nodeCheck inputs «prefix» node && checkFrom inputs («prefix» ++ [node.bounds]) ns

def checkGuard (bounds : List RatBounds) (g : NamedGuard) : Bool :=
  match bounds[g.node]? with
  | none => false
  | some I => validCheck I && decide (if guardStrict g.label then 0 < I.lo else 0 ≤ I.lo)

def graphCheck (inputs : List RatBounds) (nodes : List Node) (guards : List NamedGuard) : Bool :=
  (inputs.all validCheck && checkFrom inputs [] nodes) &&
    guards.all (checkGuard (nodes.map Node.bounds))

noncomputable def evalNode (inputs : List ℝ) (bounds : List RatBounds)
    («prefix» : List ℝ) (op : Operation) : Option ℝ :=
  match op with
  | .input i => inputs[i]?
  | .rational q => some (q : ℝ)
  | .endpoint i upper => do
      let _ ← «prefix»[i]?
      let I ← bounds[i]?
      pure ((if upper then I.hi else I.lo : ℚ) : ℝ)
  | .copy i => «prefix»[i]?
  | .add i j => readTwo «prefix» i j (fun x y => x + y)
  | .sub i j => readTwo «prefix» i j (fun x y => x - y)
  | .mul i j => readTwo «prefix» i j (fun x y => x * y)
  | .divide i j => readTwo «prefix» i j (fun x y => x / y)
  | .negate i => readOne «prefix» i (fun x => -x)
  | .square i => readOne «prefix» i (fun x => x ^ (2 : ℕ))
  | .natPower i m => readOne «prefix» i (fun x => x ^ m)
  | .rootHalf i => readOne «prefix» i (fun x => x ^ (1 / 2 : ℝ))
  | .realPower i j _ _ => readTwo «prefix» i j (fun x q => x ^ q)
  | .maximum i j => readTwo «prefix» i j max
  | .minimum i j => readTwo «prefix» i j min

noncomputable def evalFrom (inputs : List ℝ) (bounds : List RatBounds)
    («prefix» : List ℝ) : List Node → Option (List ℝ)
  | [] => some «prefix»
  | node :: ns => do
      let x ← evalNode inputs bounds «prefix» node.operation
      evalFrom inputs (bounds ++ [node.bounds]) («prefix» ++ [x]) ns

noncomputable def evalGraph (inputs : List ℝ) (nodes : List Node) : Option (List ℝ) :=
  evalFrom inputs [] [] nodes


private theorem even_power_bounds {a b x : ℝ} {n : ℕ} (hn : Even n)
    (hlo : a ≤ x) (hhi : x ≤ b) :
    (if a ≤ 0 ∧ 0 ≤ b then 0 else min (a ^ n) (b ^ n)) ≤ x ^ n ∧
      x ^ n ≤ max (a ^ n) (b ^ n) := by
  constructor
  · by_cases hc : a ≤ 0 ∧ 0 ≤ b
    · rw [ite_eq_left hc]
      exact hn.pow_nonneg x
    · rw [ite_eq_right hc]
      by_cases ha : 0 ≤ a
      · exact (min_le_left _ _).trans (pow_le_pow_left₀ ha hlo n)
      · have ha' : a ≤ 0 := (lt_of_not_ge ha).le
        have hb : b ≤ 0 := (lt_of_not_ge (fun h => hc ⟨ha', h⟩)).le
        have hp := pow_le_pow_left₀ (neg_nonneg.mpr hb) (neg_le_neg hhi) n
        have hp' : b ^ n ≤ x ^ n := by simpa only [hn.neg_pow] using hp
        exact (min_le_right _ _).trans hp'
  · by_cases hx : 0 ≤ x
    · exact (pow_le_pow_left₀ hx hhi n).trans (le_max_right _ _)
    · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
      have hp := pow_le_pow_left₀ (neg_nonneg.mpr hx') (neg_le_neg hlo) n
      have hp' : x ^ n ≤ a ^ n := by simpa only [hn.neg_pow] using hp
      exact hp'.trans (le_max_left _ _)

theorem natImage_sound {I : RatBounds} (hI : Valid I) {x : ℝ} (hx : Contains I x) (n : ℕ) :
    Valid (natImage I n) ∧ Contains (natImage I n) (x ^ n) := by
  have hm : Contains (natImage I n) (x ^ n) := by
    by_cases hz : n = 0
    · simp [natImage, hz, Contains, RatBounds.point]
    · by_cases he : n % 2 = 0
      · have hn : Even n := even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero he)
        have hp := even_power_bounds hn hx.1 hx.2
        by_cases hc : I.lo ≤ 0 ∧ 0 ≤ I.hi
        · have hr : (I.lo : ℝ) ≤ 0 ∧ 0 ≤ (I.hi : ℝ) := by exact_mod_cast hc
          simp only [ite_eq_left hr] at hp
          simpa only [natImage, ite_eq_right hz, ite_eq_left he, ite_eq_left hc,
            Contains, Rat.cast_zero, Rat.cast_max, Rat.cast_pow] using hp
        · have hr : ¬ ((I.lo : ℝ) ≤ 0 ∧ 0 ≤ (I.hi : ℝ)) := by exact_mod_cast hc
          simp only [ite_eq_right hr] at hp
          simpa only [natImage, ite_eq_right hz, ite_eq_left he, ite_eq_right hc,
            Contains, Rat.cast_min, Rat.cast_max, Rat.cast_pow] using hp
      · have hn : Odd n := Nat.not_even_iff_odd.mp (by
          intro hEven
          exact he (Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp hEven)))
        have hp : Monotone (fun z : ℝ => z ^ n) := hn.strictMono_pow.monotone
        simpa only [natImage, ite_eq_right hz, ite_eq_right he, Contains, Rat.cast_pow] using
          (And.intro (hp hx.1) (hp hx.2))
  exact ⟨valid_of_contains hm, hm⟩

private theorem lookup_relation {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) {i : ℕ} {a : α} (hi : as[i]? = some a) :
    ∃ b : β, bs[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons a₀ b₀ as bs hab htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst a
          exact ⟨b₀, rfl, hab⟩
      | succ k =>
          simp only [List.getElem?_cons_succ] at hi
          rcases ih hi with ⟨b, hb, hr⟩
          exact ⟨b, by simpa only [List.getElem?_cons_succ] using hb, hr⟩

private theorem one_reader_sound {B : List RatBounds} {v : List ℝ}
    (hB : List.Forall₂ Contains B v) (i : ℕ) (f : RatBounds → RatBounds) (g : ℝ → ℝ)
    (hf : ∀ I x, Contains I x → Contains (f I) (g x)) {R : RatBounds}
    (hr : readOne B i f = some R) :
    ∃ y : ℝ, readOne v i g = some y ∧ Contains R y := by
  cases hi : B[i]? with
  | none => simp [readOne, hi] at hr
  | some I =>
      simp only [readOne, hi, Option.map_some, Option.some.injEq] at hr
      subst R
      rcases lookup_relation hB hi with ⟨x, hx, hc⟩
      exact ⟨g x, by simp [readOne, hx], hf I x hc⟩

private theorem two_reader_sound {B : List RatBounds} {v : List ℝ}
    (hB : List.Forall₂ Contains B v) (i j : ℕ) (f : RatBounds → RatBounds → RatBounds)
    (g : ℝ → ℝ → ℝ) (hf : ∀ I J x y, Contains I x → Contains J y → Contains (f I J) (g x y))
    {R : RatBounds} (hr : readTwo B i j f = some R) :
    ∃ y : ℝ, readTwo v i j g = some y ∧ Contains R y := by
  cases hi : B[i]? with
  | none => simp [readTwo, hi] at hr
  | some I =>
      cases hj : B[j]? with
      | none => simp [readTwo, hi, hj] at hr
      | some J =>
          simp [readTwo, hi, hj] at hr
          subst R
          rcases lookup_relation hB hi with ⟨x, hxi, hxc⟩
          rcases lookup_relation hB hj with ⟨y, hyj, hyc⟩
          exact ⟨g x y, by simp [readTwo, hxi, hyj], hf I J x y hxc hyc⟩

private theorem maximum_contains {I J : RatBounds} {x y : ℝ}
    (hx : Contains I x) (hy : Contains J y) : Contains (maximumBounds I J) (max x y) := by
  simpa only [Contains, maximumBounds, Rat.cast_max] using
    (And.intro (max_le_max hx.1 hy.1) (max_le_max hx.2 hy.2))

private theorem minimum_contains {I J : RatBounds} {x y : ℝ}
    (hx : Contains I x) (hy : Contains J y) : Contains (minimumBounds I J) (min x y) := by
  simpa only [Contains, minimumBounds, Rat.cast_min] using
    (And.intro (min_le_min hx.1 hy.1) (min_le_min hx.2 hy.2))

private theorem primitive_sound {I B : List RatBounds} {x v : List ℝ}
    (hI : List.Forall₂ Contains I x) (hB : List.Forall₂ Contains B v)
    (op : Operation) (candidate : RatBounds) {R : RatBounds}
    (hr : primitiveBounds I B op candidate = some R) :
    ∃ y : ℝ, evalNode x B v op = some y ∧ Contains R y := by
  cases op with
  | input i =>
      exact lookup_relation hI hr
  | rational q =>
      simp only [primitiveBounds, Option.some.injEq] at hr
      subst R
      exact ⟨(q : ℝ), rfl, by simp [Contains, RatBounds.point]⟩
  | endpoint i upper =>
      cases hi : B[i]? with
      | none => simp [primitiveBounds, readOne, hi] at hr
      | some J =>
          simp only [primitiveBounds, readOne, hi, Option.map_some, Option.some.injEq] at hr
          subst R
          rcases lookup_relation hB hi with ⟨y, hy, _hc⟩
          exact ⟨((if upper then J.hi else J.lo : ℚ) : ℝ),
            by simp [evalNode, hi, hy], by simp [Contains, RatBounds.point]⟩
  | copy i =>
      exact lookup_relation hB hr
  | add i j =>
      exact two_reader_sound hB i j RatBounds.add (fun a b => a + b)
        (fun _ _ _ _ ha hb => contains_add (valid_of_contains ha) (valid_of_contains hb) ha hb) hr
  | sub i j =>
      exact two_reader_sound hB i j RatBounds.sub (fun a b => a - b)
        (fun _ _ _ _ ha hb => contains_sub (valid_of_contains ha) (valid_of_contains hb) ha hb) hr
  | mul i j =>
      exact two_reader_sound hB i j RatBounds.mul (fun a b => a * b)
        (fun _ _ _ _ ha hb => contains_mul (valid_of_contains ha) (valid_of_contains hb) ha hb) hr
  | negate i =>
      exact one_reader_sound hB i negate (fun a => -a)
        (fun _ _ ha => contains_negate (valid_of_contains ha) ha) hr
  | square i =>
      exact one_reader_sound hB i (fun A => natImage A 2) (fun a => a ^ (2 : ℕ))
        (fun _ _ ha => (natImage_sound (valid_of_contains ha) ha 2).2) hr
  | natPower i m =>
      by_cases hm : m ≤ 16
      · simp only [primitiveBounds, ite_eq_left hm] at hr
        exact one_reader_sound hB i (fun A => natImage A m) (fun a => a ^ m)
          (fun _ _ ha => (natImage_sound (valid_of_contains ha) ha m).2) hr
      · simp [primitiveBounds, hm] at hr
  | maximum i j =>
      exact two_reader_sound hB i j maximumBounds max (fun _ _ _ _ ha hb => maximum_contains ha hb) hr
  | minimum i j =>
      exact two_reader_sound hB i j minimumBounds min (fun _ _ _ _ ha hb => minimum_contains ha hb) hr
  | divide i j =>
      cases hi : B[i]? with
      | none => simp [primitiveBounds, hi] at hr
      | some A =>
          cases hj : B[j]? with
          | none => simp [primitiveBounds, hi, hj] at hr
          | some C =>
              by_cases hp : 0 < C.lo
              · simp [primitiveBounds, hi, hj, hp] at hr
                subst R
                rcases lookup_relation hB hi with ⟨a, hai, ha⟩
                rcases lookup_relation hB hj with ⟨b, hbj, hb⟩
                exact ⟨a / b, by simp [evalNode, readTwo, hai, hbj],
                  (contains_positiveDivide (valid_of_contains ha) (valid_of_contains hb) hp ha hb).2⟩
              · simp [primitiveBounds, hi, hj, hp] at hr
  | rootHalf i =>
      cases hi : B[i]? with
      | none => simp [primitiveBounds, hi] at hr
      | some A =>
          by_cases hp : RationalPower.rootFence A 1 2 candidate.lo candidate.hi = true
          · simp [primitiveBounds, hi, hp] at hr
            subst R
            rcases lookup_relation hB hi with ⟨a, hai, ha⟩
            refine ⟨a ^ (1 / 2 : ℝ), by simp [evalNode, readOne, hai], ?_⟩
            simpa only [Nat.cast_one, Nat.cast_ofNat] using RationalPower.rootFence_sound hp ha
          · simp [primitiveBounds, hi, hp] at hr
  | realPower i j P N =>
      cases hi : B[i]? with
      | none => simp [primitiveBounds, hi] at hr
      | some A =>
          cases hj : B[j]? with
          | none => simp [primitiveBounds, hi, hj] at hr
          | some Q =>
              by_cases hp : signedPowerCheck A Q P N = true
              · simp [primitiveBounds, hi, hj, hp] at hr
                subst R
                rcases lookup_relation hB hi with ⟨a, hai, ha⟩
                rcases lookup_relation hB hj with ⟨q, hqj, hq⟩
                exact ⟨a ^ q, by simp [evalNode, readTwo, hai, hqj],
                  (signedPowerCheck_sound hp ha hq).2⟩
              · simp [primitiveBounds, hi, hj, hp] at hr

theorem nodeCheck_sound {I B : List RatBounds} {x v : List ℝ} {node : Node}
    (hI : List.Forall₂ Contains I x) (hB : List.Forall₂ Contains B v)
    (h : nodeCheck I B node = true) :
    ∃ y : ℝ, evalNode x B v node.operation = some y ∧ Valid node.bounds ∧ Contains node.bounds y := by
  have hc := (Bool.and_eq_true_iff.mp h).2
  cases hr : primitiveBounds I B node.operation node.bounds with
  | none => simp [nodeCheck, hr] at h
  | some R =>
      have he : enclosureCheck R node.bounds = true := by simpa only [hr] using hc
      rcases primitive_sound hI hB node.operation node.bounds hr with ⟨y, hy, hR⟩
      have hj := enclosureCheck_sound he hR
      exact ⟨y, hy, hj.1, hj.2⟩

private theorem append_relation_one {I : List RatBounds} {v : List ℝ}
    (h : List.Forall₂ Contains I v) {J : RatBounds} {y : ℝ} (hy : Contains J y) :
    List.Forall₂ Contains (I ++ [J]) (v ++ [y]) := by
  induction h with
  | nil => exact List.Forall₂.cons hy List.Forall₂.nil
  | cons hab ht ih => exact List.Forall₂.cons hab ih

theorem checkFrom_sound {I B : List RatBounds} {x v : List ℝ} {nodes : List Node}
    (hI : List.Forall₂ Contains I x) (hB : List.Forall₂ Contains B v)
    (h : checkFrom I B nodes = true) :
    ∃ ys : List ℝ, evalFrom x B v nodes = some ys ∧
      List.Forall₂ Contains (B ++ nodes.map Node.bounds) ys := by
  induction nodes generalizing B v with
  | nil => exact ⟨v, rfl, by simpa using hB⟩
  | cons node ns ih =>
      rcases Bool.and_eq_true_iff.mp h with ⟨hc, ht⟩
      rcases nodeCheck_sound hI hB hc with ⟨y, hy, _hvalid, hmem⟩
      rcases ih (append_relation_one hB hmem) ht with ⟨ys, heval, hrel⟩
      refine ⟨ys, ?_, ?_⟩
      · simpa [evalFrom, hy] using heval
      · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hrel

private theorem checkFrom_refs {I B : List RatBounds} {nodes : List Node}
    (h : checkFrom I B nodes = true) {k : ℕ} {node : Node} (hk : nodes[k]? = some node) :
    referencesCheck I.length (B.length + k) node.operation = true := by
  induction nodes generalizing B k with
  | nil => simp at hk
  | cons first ns ih =>
      have hp := Bool.and_eq_true_iff.mp h
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst node
          simpa only [Nat.add_zero] using (Bool.and_eq_true_iff.mp hp.1).1
      | succ k =>
          simp only [List.getElem?_cons_succ] at hk
          have ht := ih hp.2 hk
          simpa only [List.length_append, List.length_singleton, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm] using ht

theorem graphCheck_topological {I : List RatBounds} {nodes : List Node} {guards : List NamedGuard}
    (h : graphCheck I nodes guards = true) {k : ℕ} {node : Node} (hk : nodes[k]? = some node) :
    (∀ i ∈ references node.operation, i < k) ∧
      (match node.operation with | .input i => i < I.length | _ => True) := by
  have hp := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).1)
  have hr : referencesCheck I.length k node.operation = true := by
    simpa only [List.length_nil, Nat.zero_add] using checkFrom_refs hp.2 hk
  rcases Bool.and_eq_true_iff.mp hr with ⟨hold, hinput⟩
  refine ⟨?_, ?_⟩
  · intro i hi
    exact of_decide_eq_true ((List.all_eq_true.mp hold) i hi)
  · cases hop : node.operation <;> simp_all only [decide_eq_true_eq]

theorem graphCheck_rejects_bad_reference {I : List RatBounds} {nodes : List Node}
    {guards : List NamedGuard} {k i : ℕ} {node : Node} (hk : nodes[k]? = some node)
    (hi : i ∈ references node.operation) (hbad : k ≤ i) : graphCheck I nodes guards = false := by
  cases ht : graphCheck I nodes guards with
  | false => rfl
  | true =>
      have hf := (graphCheck_topological ht hk).1 i hi
      exact False.elim (Nat.not_lt_of_ge hbad hf)

theorem graphCheck_rejects_missing_input {I : List RatBounds} {nodes : List Node}
    {guards : List NamedGuard} {k i : ℕ} {node : Node} (hk : nodes[k]? = some node)
    (hop : node.operation = .input i) (hbad : I.length ≤ i) : graphCheck I nodes guards = false := by
  cases ht : graphCheck I nodes guards with
  | false => rfl
  | true =>
      have hf : i < I.length := by
        simpa only [hop] using (graphCheck_topological ht hk).2
      exact False.elim (Nat.not_lt_of_ge hbad hf)

private theorem relation_of_bounds_map {nodes : List Node} {ys : List ℝ}
    (h : List.Forall₂ Contains (nodes.map Node.bounds) ys) :
    List.Forall₂ (fun node y => Contains node.bounds y) nodes ys := by
  induction nodes generalizing ys with
  | nil => cases h; exact List.Forall₂.nil
  | cons node ns ih =>
      cases h with
      | cons hc ht => exact List.Forall₂.cons hc (ih ht)

theorem graphCheck_sound {I : List RatBounds} {x : List ℝ} {nodes : List Node}
    {guards : List NamedGuard} (hI : List.Forall₂ Contains I x) (h : graphCheck I nodes guards = true) :
    ∃ ys : List ℝ, evalGraph x nodes = some ys ∧
      List.Forall₂ (fun node y => Contains node.bounds y) nodes ys ∧
      ∀ g ∈ guards, ∃ y : ℝ, ys[g.node]? = some y ∧ guardHolds g.label y := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hprefix, hguards⟩
  have ht := (Bool.and_eq_true_iff.mp hprefix).2
  rcases checkFrom_sound hI List.Forall₂.nil ht with ⟨ys, heval, hrel⟩
  have hrel' : List.Forall₂ Contains (nodes.map Node.bounds) ys := by simpa using hrel
  refine ⟨ys, heval, relation_of_bounds_map hrel', ?_⟩
  intro g hg
  have hguard : checkGuard (nodes.map Node.bounds) g = true := (List.all_eq_true.mp hguards) g hg
  cases hi : (nodes.map Node.bounds)[g.node]? with
  | none => simp [checkGuard, hi] at hguard
  | some J =>
      have hp : validCheck J && decide (if guardStrict g.label then 0 < J.lo else 0 ≤ J.lo : Prop) = true := by
        simpa [checkGuard, hi] using hguard
      have hs : (if guardStrict g.label then 0 < J.lo else 0 ≤ J.lo : Prop) :=
        of_decide_eq_true ((Bool.and_eq_true_iff.mp hp).2)
      rcases lookup_relation hrel' hi with ⟨y, hy, hmem⟩
      refine ⟨y, hy, ?_⟩
      cases hstrict : guardStrict g.label with
      | false =>
          simp only [hstrict, Bool.false_eq_true, ite_false] at hs
          have hz : 0 ≤ y := (show (0 : ℝ) ≤ (J.lo : ℝ) by exact_mod_cast hs).trans hmem.1
          simpa only [guardHolds, hstrict, Bool.false_eq_true, ite_false] using hz
      | true =>
          simp only [hstrict, ite_true] at hs
          have hz : 0 < y := (show (0 : ℝ) < (J.lo : ℝ) by exact_mod_cast hs).trans_le hmem.1
          simpa only [guardHolds, hstrict, ite_true] using hz

end HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
