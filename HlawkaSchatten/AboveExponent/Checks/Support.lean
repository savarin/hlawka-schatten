/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.Powers
public import HlawkaSchatten.AboveExponent.Checks.ScalarMaximum
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Exact scalar and finite support bounds

Quadratic-root comparisons use rational pairs, without assuming that
the root is irrational or that evaluation is injective. The scalar
checks include all closed interval and vanishing-denominator cases.
-/

@[expose] public section

namespace HlawkaSchatten.AboveExponent.Checks.Support

structure Quad where
  u : ℚ
  v : ℚ

def qr (a : ℚ) : Quad := ⟨a, 0⟩
def qa (x y : Quad) : Quad := ⟨x.u + y.u, x.v + y.v⟩
def qn (x : Quad) : Quad := ⟨-x.u, -x.v⟩
def qs (x y : Quad) : Quad := qa x (qn y)
def qc (a : ℚ) (x : Quad) : Quad := ⟨a * x.u, a * x.v⟩
def qm (J : ℚ) (x y : Quad) : Quad :=
  ⟨x.u * y.u + x.v * y.v * J, x.u * y.v + x.v * y.u⟩
/-- Square-and-multiply power: `qpb J x fuel n` is `x ^ n` whenever `n ≤ fuel`. The fuel makes the
recursion structural, so the kernel evaluates it directly; about `2 log₂ n` products replace `n`. -/
def qpb (J : ℚ) (x : Quad) : ℕ → ℕ → Quad
  | 0, _ => qr 1
  | fuel + 1, n =>
    if n = 0 then qr 1 else
    let h := qpb J x fuel (n / 2)
    let h2 := qm J h h
    if n % 2 = 0 then h2 else qm J h2 x

def qp (J : ℚ) (x : Quad) (n : ℕ) : Quad := qpb J x n n

private noncomputable def qe (J : ℚ) (x : Quad) : ℝ :=
  (x.u : ℝ) + (x.v : ℝ) * Real.sqrt (J : ℝ)

private theorem qe_rat (J a : ℚ) : qe J (qr a) = (a : ℝ) := by
  simp [qe, qr]

private theorem qe_add (J : ℚ) (x y : Quad) :
    qe J (qa x y) = qe J x + qe J y := by
  simp only [qe, qa, Rat.cast_add]
  ring

private theorem qe_sub (J : ℚ) (x y : Quad) :
    qe J (qs x y) = qe J x - qe J y := by
  simp only [qe, qs, qa, qn, Rat.cast_add, Rat.cast_neg]
  ring

private theorem qe_scale (J a : ℚ) (x : Quad) : qe J (qc a x) = (a : ℝ) * qe J x := by
  simp only [qe, qc, Rat.cast_mul]
  ring

private theorem qe_mul {J : ℚ} (hJ : 0 ≤ J) (x y : Quad) :
    qe J (qm J x y) = qe J x * qe J y := by
  have hJ' : (0 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hs := Real.sq_sqrt hJ'
  simp only [qe, qm, Rat.cast_add, Rat.cast_mul]
  calc
    _ = (x.u : ℝ) * (y.u : ℝ) +
        ((x.u : ℝ) * (y.v : ℝ) + (x.v : ℝ) * (y.u : ℝ)) * Real.sqrt (J : ℝ) +
        (x.v : ℝ) * (y.v : ℝ) * (Real.sqrt (J : ℝ)) ^ 2 := by rw [hs]; ring
    _ = _ := by ring

private theorem qe_qpb {J : ℚ} (hJ : 0 ≤ J) (x : Quad) :
    ∀ fuel n, n ≤ fuel → qe J (qpb J x fuel n) = (qe J x) ^ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    simp [qpb, qe_rat]
  | succ fuel ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [qpb, qe_rat]
    · have hhalf : n / 2 ≤ fuel := by omega
      have hrec := ih (n / 2) hhalf
      have hsplit := Nat.div_add_mod n 2
      by_cases hpar : n % 2 = 0
      · simp only [qpb, h0, ite_false, hpar, ite_true, qe_mul hJ, hrec]
        rw [← pow_add]
        congr 1
        omega
      · simp only [qpb, h0, ite_false, hpar, qe_mul hJ, hrec]
        rw [← pow_add, ← pow_succ]
        congr 1
        omega

private theorem qe_pow {J : ℚ} (hJ : 0 ≤ J) (x : Quad) (n : ℕ) :
    qe J (qp J x n) = (qe J x) ^ n :=
  qe_qpb hJ x n n le_rfl

def qnn (J : ℚ) (x : Quad) : Bool :=
  if J = 0 ∨ x.v = 0 then decide (0 ≤ x.u)
  else if 0 ≤ x.u then
    if 0 ≤ x.v then true else decide (J * x.v ^ 2 ≤ x.u ^ 2)
  else if 0 ≤ x.v then decide (x.u ^ 2 ≤ J * x.v ^ 2) else false

private theorem qnn_iff {J : ℚ} (hJ : 0 ≤ J) (x : Quad) :
    qnn J x = true ↔ 0 ≤ qe J x := by
  have hJ' : (0 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hr := Real.sqrt_nonneg (J : ℝ)
  have hs := Real.sq_sqrt hJ'
  by_cases h0 : J = 0
  · subst J
    simp [qnn, qe]
  by_cases hv0 : x.v = 0
  · simp [qnn, qe, hv0]
  by_cases hu : 0 ≤ x.u
  · have hu' : (0 : ℝ) ≤ (x.u : ℝ) := by exact_mod_cast hu
    by_cases hv : 0 ≤ x.v
    · have hv' : (0 : ℝ) ≤ (x.v : ℝ) := by exact_mod_cast hv
      simp only [qnn, h0, hv0, false_or, ite_false, hu, ite_true, hv]
      exact iff_of_true trivial (add_nonneg hu' (mul_nonneg hv' hr))
    · have hv' : (x.v : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hv)
      have hn : 0 ≤ -(x.v : ℝ) * Real.sqrt (J : ℝ) :=
        mul_nonneg (neg_nonneg.mpr hv') hr
      have he : (-(x.v : ℝ) * Real.sqrt (J : ℝ)) ^ 2 =
          (J : ℝ) * (x.v : ℝ) ^ 2 := by rw [mul_pow, neg_sq, hs]; ring
      simp only [qnn, h0, hv0, false_or, ite_false, hu, ite_true, hv, decide_eq_true_eq]
      rw [show (J * x.v ^ 2 ≤ x.u ^ 2) ↔
        (J : ℝ) * (x.v : ℝ) ^ 2 ≤ (x.u : ℝ) ^ 2 by norm_cast]
      rw [← he, sq_le_sq₀ hn hu']
      unfold qe
      constructor <;> intro h <;> linarith
  · have hu' : (x.u : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hu)
    by_cases hv : 0 ≤ x.v
    · have hv' : (0 : ℝ) ≤ (x.v : ℝ) := by exact_mod_cast hv
      have hn : 0 ≤ (x.v : ℝ) * Real.sqrt (J : ℝ) := mul_nonneg hv' hr
      have he : ((x.v : ℝ) * Real.sqrt (J : ℝ)) ^ 2 =
          (J : ℝ) * (x.v : ℝ) ^ 2 := by rw [mul_pow, hs]; ring
      simp only [qnn, h0, hv0, false_or, ite_false, hu, hv, ite_true, decide_eq_true_eq]
      rw [show (x.u ^ 2 ≤ J * x.v ^ 2) ↔
        (x.u : ℝ) ^ 2 ≤ (J : ℝ) * (x.v : ℝ) ^ 2 by norm_cast]
      rw [← he, ← neg_sq (x.u : ℝ), sq_le_sq₀ (neg_nonneg.mpr hu'.le) hn]
      unfold qe
      constructor <;> intro h <;> linarith
    · have hv' : (x.v : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hv)
      have hn := mul_nonpos_of_nonpos_of_nonneg hv' hr
      simp only [qnn, h0, hv0, false_or, ite_false, hu, hv, Bool.false_eq_true, false_iff]
      unfold qe
      linarith

def pointOK (k r : ℕ) (c d e B J : ℚ) (y : Quad) : Bool :=
  let v := qa (qr B) (qc d y)
  let w := qa (qr c) (qc e y)
  qnn J y && (qnn J v && (qnn J w && qnn J (qs (qp J v k) (qm J (qp J w k) (qp J y r)))))

private theorem pointOK_sound {k r : ℕ} (hk : 0 < k) {c d e B J : ℚ}
    (hJ : 0 ≤ J) {y : Quad} (h : pointOK k r c d e B J y = true) :
    ((c : ℝ) + (e : ℝ) * qe J y) * (qe J y) ^ ((r : ℝ) / (k : ℝ)) ≤
      (B : ℝ) + (d : ℝ) * qe J y := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hy, h⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hv, h⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hw, hp⟩
  have hy' := (qnn_iff hJ y).mp hy
  have hv' := (qnn_iff hJ _).mp hv
  have hw' := (qnn_iff hJ _).mp hw
  have hp' := (qnn_iff hJ _).mp hp
  simp only [qe_add, qe_scale, qe_rat] at hv' hw'
  simp only [qe_sub, qe_pow hJ, qe_mul hJ, qe_add, qe_scale, qe_rat] at hp'
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  apply (Real.rpow_le_rpow_iff
    (mul_nonneg hw' (Real.rpow_nonneg hy' _)) hv' hk').mp
  rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow,
    RationalPower.rpow_natFraction_pow hy' r hk]
  linarith only [hp']

def coefA (r : ℕ) (d e : ℚ) : ℚ := (r : ℚ) * d * e
def coefB (k r : ℕ) (c d e B : ℚ) : ℚ :=
  ((k : ℚ) + (r : ℚ)) * e * B - ((k : ℚ) - (r : ℚ)) * d * c
def coefG (r : ℕ) (c B : ℚ) : ℚ := (r : ℚ) * c * B

def candidateOK (k r : ℕ) (c d e L H B J : ℚ) (y : Quad) : Bool :=
  if qnn J (qs (qr L) y) || qnn J (qs y (qr H)) then true
  else pointOK k r c d e B J y

def scalarGuards (k r : ℕ) (c d e L H : ℚ) : Bool :=
  decide (0 < r ∧ r < k ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ L ∧ L ≤ H)

/-- The complete exact quotient test, with a signed proposed upper bound. -/
def plainCheck (k r : ℕ) (c d e L H B : ℚ) : Bool :=
  scalarGuards k r c d e L H &&
    (pointOK k r c d e B 0 (qr L) && (pointOK k r c d e B 0 (qr H) &&
      if L = H then true
      else if L = 0 ∧ B = 0 then decide (c = 0)
      else if B + d * L = 0 then true
      else
        let a := coefA r d e
        let b := coefB k r c d e B
        let g := coefG r c B
        if b < 0 ∧ 0 < g then
          if a = 0 then candidateOK k r c d e L H B 0 (qr (g / (-b)))
          else
            let J := b ^ 2 - 4 * a * g
            if 0 < J then
              candidateOK k r c d e L H B J ⟨-b / (2 * a), -1 / (2 * a)⟩
            else true
        else true))

/-- The uncapped scalar contribution. -/
noncomputable def plainValue (k r : ℕ) (c d e : ℚ) (y : ℝ) : ℝ :=
  ((c : ℝ) + (e : ℝ) * y) * y ^ ((r : ℝ) / (k : ℝ)) - (d : ℝ) * y

/-- Split the capped bonus at the closed point one; the shifted bound stays signed. -/
def cappedCheck (k r : ℕ) (c d e L H B : ℚ) : Bool :=
  scalarGuards k r c d e L H &&
    if H ≤ 1 then plainCheck k r c d e L H B
    else if 1 ≤ L then plainCheck k r c d 0 L H (B - e)
    else plainCheck k r c d e L 1 B && plainCheck k r c d 0 1 H (B - e)

/-- The scalar contribution with a bonus capped at one. -/
noncomputable def cappedValue (k r : ℕ) (c d e : ℚ) (y : ℝ) : ℝ :=
  (c : ℝ) * y ^ ((r : ℝ) / (k : ℝ)) - (d : ℝ) * y +
    (e : ℝ) * min 1 (y ^ (1 + (r : ℝ) / (k : ℝ)))

/-- Both shared scalar classes use the same quotient engine. -/
inductive ScalarMode where
  | plain
  | capped
  deriving DecidableEq, Repr, Inhabited

/-- Every numerical hypothesis is part of the exact scalar check. -/
structure ScalarRequest where
  k : ℕ
  r : ℕ
  c : ℚ
  d : ℚ
  e : ℚ
  lo : ℚ
  hi : ℚ
  bound : ℚ
  mode : ScalarMode
  deriving DecidableEq, Repr, Inhabited

def ScalarRequest.check (R : ScalarRequest) : Bool :=
  match R.mode with
  | .plain => plainCheck R.k R.r R.c R.d R.e R.lo R.hi R.bound
  | .capped => cappedCheck R.k R.r R.c R.d R.e R.lo R.hi R.bound

noncomputable def ScalarRequest.value (R : ScalarRequest) (y : ℝ) : ℝ :=
  match R.mode with
  | .plain => plainValue R.k R.r R.c R.d R.e y
  | .capped => cappedValue R.k R.r R.c R.d R.e y

/-- A literal signed offset and independently variable scalar arguments. -/
structure Branch where
  offset : ℚ
  requests : List ScalarRequest
  deriving DecidableEq, Repr, Inhabited

def Branch.bound (B : Branch) : ℚ := B.offset + (B.requests.map ScalarRequest.bound).sum
def Branch.check (B : Branch) : Bool := B.requests.all ScalarRequest.check
def Branch.request (B : Branch) (i : ℕ) : ScalarRequest := B.requests.getD i default

noncomputable def Branch.value (B : Branch) (y : ℕ → ℝ) : ℝ :=
  (B.offset : ℝ) + ∑ i ∈ Finset.range B.requests.length, (B.request i).value (y i)

def maximum : List ℚ → ℚ
  | [] => 0
  | [a] => a
  | a :: b :: bs => max a (maximum (b :: bs))

/-- A column's alternatives must be nonempty; their maximum is taken before the row sum. -/
structure Column where
  branches : List Branch
  deriving DecidableEq, Repr, Inhabited

def Column.check (C : Column) : Bool := decide (C.branches ≠ []) && C.branches.all Branch.check
def Column.bound (C : Column) : ℚ := maximum (C.branches.map Branch.bound)
def Column.branch (C : Column) (i : ℕ) : Branch := C.branches.getD i default

/-- Geometry and coverage are not part of a numerical support row. -/
structure Row where
  fee : ℚ
  target : ℚ
  columns : List Column
  deriving DecidableEq, Repr, Inhabited

def Row.column (R : Row) (i : ℕ) : Column := R.columns.getD i default

def Row.check (R : Row) : Bool :=
  R.columns.all Column.check && decide (R.fee + (R.columns.map Column.bound).sum < R.target)

noncomputable def Row.value (R : Row) (choose : ℕ → ℕ) (y : ℕ → ℕ → ℝ) : ℝ :=
  (R.fee : ℝ) + ∑ i ∈ Finset.range R.columns.length,
    ((R.column i).branch (choose i)).value (y i)

private theorem candidateOK_inside {k r : ℕ} {c d e L H B J : ℚ} (hJ : 0 ≤ J)
    {y : Quad} (hy : (L : ℝ) < qe J y ∧ qe J y < (H : ℝ))
    (h : candidateOK k r c d e L H B J y = true) : pointOK k r c d e B J y = true := by
  have hL : qnn J (qs (qr L) y) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have ht := (qnn_iff hJ _).mp hh
    rw [qe_sub, qe_rat] at ht
    linarith [hy.1]
  have hH : qnn J (qs y (qr H)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have ht := (qnn_iff hJ _).mp hh
    rw [qe_sub, qe_rat] at ht
    linarith [hy.2]
  simpa only [candidateOK, hL, hH, Bool.false_or, Bool.false_eq_true, ite_false] using h

private noncomputable def ratioValue (k r : ℕ) (c d e B : ℚ) (y : ℝ) : ℝ :=
  (((c : ℝ) + (e : ℝ) * y) * y ^ ((r : ℝ) / (k : ℝ))) /
    ((B : ℝ) + (d : ℝ) * y)

set_option maxHeartbeats 800000 in
-- Allow normalization of the generic quotient and critical-point polynomials.
private theorem ratio_hasDeriv {k r : ℕ} (hk : 0 < k) (c d e B : ℚ) {y : ℝ}
    (hy : 0 < y) (hQ : (B : ℝ) + (d : ℝ) * y ≠ 0) :
    HasDerivAt (ratioValue k r c d e B)
      (y ^ ((r : ℝ) / (k : ℝ) - 1) *
        ((coefA r d e : ℝ) * y ^ 2 + (coefB k r c d e B : ℝ) * y +
          (coefG r c B : ℝ)) / ((k : ℝ) * ((B : ℝ) + (d : ℝ) * y) ^ 2)) y := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hlin : HasDerivAt (fun z : ℝ => (c : ℝ) + (e : ℝ) * z) (e : ℝ) y :=
    by simpa using ((hasDerivAt_id y).const_mul (e : ℝ)).const_add (c : ℝ)
  have hden : HasDerivAt (fun z : ℝ => (B : ℝ) + (d : ℝ) * z) (d : ℝ) y :=
    by simpa using ((hasDerivAt_id y).const_mul (d : ℝ)).const_add (B : ℝ)
  have hp := Real.hasDerivAt_rpow_const (x := y) (p := (r : ℝ) / (k : ℝ)) (Or.inl hy.ne')
  have he : y ^ ((r : ℝ) / (k : ℝ)) = y ^ ((r : ℝ) / (k : ℝ) - 1) * y := by
    rw [Real.rpow_sub hy, Real.rpow_one, div_mul_cancel₀ _ hy.ne']
  convert (hlin.mul hp).div hden hQ using 1
  all_goals try dsimp only [ratioValue, coefA, coefB, coefG]
  all_goals try rfl
  push_cast
  simp only [Pi.mul_apply]
  rw [he]
  field_simp [hk', hQ]; ring

set_option maxHeartbeats 800000 in
-- Allow normalization of the generic quotient and critical-point polynomials.
private theorem ratio_le_of_downward {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    {c d e L H B : ℚ} (hL : 0 ≤ L) (hLH : L ≤ H) (ha : 0 ≤ coefA r d e)
    (hQ : ∀ y ∈ Set.Icc (L : ℝ) (H : ℝ), 0 < (B : ℝ) + (d : ℝ) * y)
    (hleft : ratioValue k r c d e B (L : ℝ) ≤ 1)
    (hright : ratioValue k r c d e B (H : ℝ) ≤ 1)
    (hdown : ∀ y ∈ Set.Ioo (L : ℝ) (H : ℝ),
      (coefA r d e : ℝ) * y ^ 2 + (coefB k r c d e B : ℝ) * y + (coefG r c B : ℝ) = 0 →
      2 * (coefA r d e : ℝ) * y + (coefB k r c d e B : ℝ) < 0 →
      ratioValue k r c d e B y ≤ 1)
    {y : ℝ} (hy : y ∈ Set.Icc (L : ℝ) (H : ℝ)) : ratioValue k r c d e B y ≤ 1 := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have ht : 0 ≤ (r : ℝ) / (k : ℝ) := (div_pos hrR hkR).le
  have hLR : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hHR : (L : ℝ) ≤ (H : ℝ) := by exact_mod_cast hLH
  have haR : (0 : ℝ) ≤ (coefA r d e : ℝ) := by exact_mod_cast ha
  have hcont : ContinuousOn (ratioValue k r c d e B) (Set.Icc (L : ℝ) (H : ℝ)) := by
    apply ContinuousOn.div
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).mul
        (Real.continuous_rpow_const ht)).continuousOn
    · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    · intro z hz
      exact (hQ z hz).ne'
  have hdiff : DifferentiableOn ℝ (ratioValue k r c d e B) (Set.Ioo (L : ℝ) (H : ℝ)) := by
    intro z hz
    exact (ratio_hasDeriv (r := r) hk c d e B (hLR.trans_lt hz.1)
      (hQ z ⟨hz.1.le, hz.2.le⟩).ne').differentiableAt.differentiableWithinAt
  apply ScalarMaximum.le_of_endpoints_stationary hHR hcont hdiff hleft hright ?_ hy
  intro z hz hdz
  have hz0 : 0 < z := hLR.trans_lt hz.1
  have hQz := hQ z ⟨hz.1.le, hz.2.le⟩
  have hd := ratio_hasDeriv (r := r) hk c d e B hz0 hQz.ne'
  have hfactor : 0 < z ^ ((r : ℝ) / (k : ℝ) - 1) /
      ((k : ℝ) * ((B : ℝ) + (d : ℝ) * z) ^ 2) :=
    div_pos (Real.rpow_pos_of_pos hz0 _) (mul_pos hkR (sq_pos_of_pos hQz))
  have hzero : (coefA r d e : ℝ) * z ^ 2 +
      (coefB k r c d e B : ℝ) * z + (coefG r c B : ℝ) = 0 := by
    have he := hd.deriv
    rw [hdz] at he
    have hm : (z ^ ((r : ℝ) / (k : ℝ) - 1) /
        ((k : ℝ) * ((B : ℝ) + (d : ℝ) * z) ^ 2)) *
        ((coefA r d e : ℝ) * z ^ 2 + (coefB k r c d e B : ℝ) * z +
          (coefG r c B : ℝ)) = 0 := by
      rw [div_mul_eq_mul_div]
      exact he.symm
    exact (mul_eq_zero.mp hm).resolve_left hfactor.ne'
  by_cases hv : 2 * (coefA r d e : ℝ) * z + (coefB k r c d e B : ℝ) < 0
  · exact hdown z hz hzero hv
  have hv' := le_of_not_gt hv
  have hsub : Set.Icc z (H : ℝ) ⊆ Set.Icc (L : ℝ) (H : ℝ) :=
    fun t ht' => ⟨hz.1.le.trans ht'.1, ht'.2⟩
  have hm : MonotoneOn (ratioValue k r c d e B) (Set.Icc z (H : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc z (H : ℝ)) (hcont.mono hsub)
    · intro t ht'
      simp only [interior_Icc] at ht'
      exact (ratio_hasDeriv (r := r) hk c d e B (hz0.trans ht'.1)
        (hQ t (hsub ⟨ht'.1.le, ht'.2.le⟩)).ne').differentiableAt.differentiableWithinAt
    · intro t ht'
      simp only [interior_Icc] at ht'
      have hW : 0 ≤ (coefA r d e : ℝ) * t ^ 2 +
          (coefB k r c d e B : ℝ) * t + (coefG r c B : ℝ) := by
        have he : (coefA r d e : ℝ) * t ^ 2 + (coefB k r c d e B : ℝ) * t +
            (coefG r c B : ℝ) = (t - z) * ((coefA r d e : ℝ) * (t - z) +
              (2 * (coefA r d e : ℝ) * z + (coefB k r c d e B : ℝ))) := by
          nlinarith only [hzero]
        rw [he]
        exact mul_nonneg (sub_nonneg.mpr ht'.1.le)
          (add_nonneg (mul_nonneg haR (sub_nonneg.mpr ht'.1.le)) hv')
      rw [(ratio_hasDeriv (r := r) hk c d e B (hz0.trans ht'.1)
        (hQ t (hsub ⟨ht'.1.le, ht'.2.le⟩)).ne').deriv]
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (hz0.trans ht'.1).le _) hW)
        (mul_nonneg hkR.le (sq_nonneg _))
  exact (hm ⟨le_rfl, hz.2.le⟩ ⟨hz.2.le, le_rfl⟩ hz.2.le).trans hright

set_option maxHeartbeats 800000 in
-- Allow normalization of the generic quotient and critical-point polynomials.
/-- Acceptance proves the whole closed-interval plain bound, including all degenerate cases. -/
theorem plainCheck_sound {k r : ℕ} {c d e L H B : ℚ}
    (h : plainCheck k r c d e L H B = true) {y : ℝ}
    (hy : (L : ℝ) ≤ y ∧ y ≤ (H : ℝ)) : plainValue k r c d e y ≤ (B : ℝ) := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hguards, hbody⟩
  have hg : 0 < r ∧ r < k ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ L ∧ L ≤ H := by
    simpa only [scalarGuards, decide_eq_true_eq] using hguards
  rcases hg with ⟨hr, hrk, hc, hd, he, hL, hLH⟩
  have hk : 0 < k := hr.trans hrk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have ht : 0 < (r : ℝ) / (k : ℝ) := div_pos hrR hkR
  have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hLR : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLHR : (L : ℝ) ≤ (H : ℝ) := by exact_mod_cast hLH
  rcases Bool.and_eq_true_iff.mp hbody with ⟨hPL, hbody⟩
  rcases Bool.and_eq_true_iff.mp hbody with ⟨hPH, hrest⟩
  have hleft := pointOK_sound hk (by norm_num : (0 : ℚ) ≤ 0) hPL
  have hright := pointOK_sound hk (by norm_num : (0 : ℚ) ≤ 0) hPH
  rw [qe_rat] at hleft hright
  by_cases hpoint : L = H
  · have heq : y = (L : ℝ) := by
      apply le_antisymm
      · simpa only [hpoint] using hy.2
      · exact hy.1
    rw [heq]
    unfold plainValue
    linarith only [hleft]
  by_cases hzero : L = 0 ∧ B = 0
  · have hc0 : c = 0 := by
      have hh := hrest
      rw [ite_eq_right hpoint, ite_eq_left hzero] at hh
      exact of_decide_eq_true hh
    rcases hzero with ⟨rfl, rfl⟩
    subst c
    have hy0 : 0 ≤ y := by simpa using hy.1
    by_cases hyz : y = 0
    · subst y
      simp [plainValue, Real.zero_rpow ht.ne']
    have hyp : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
    have hHp : (0 : ℝ) < (H : ℝ) := hyp.trans_le hy.2
    have heH : (e : ℝ) * (H : ℝ) ^ ((r : ℝ) / (k : ℝ)) ≤ (d : ℝ) := by
      apply (mul_le_mul_iff_right₀ hHp).mp
      norm_num only [Rat.cast_zero, zero_add] at hright
      nlinarith only [hright]
    have hey : (e : ℝ) * y ^ ((r : ℝ) / (k : ℝ)) ≤ (d : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0 hy.2 ht.le) heR).trans heH
    have hm := mul_le_mul_of_nonneg_right hey hy0
    unfold plainValue
    norm_num only [Rat.cast_zero, zero_add]
    nlinarith only [hm]
  by_cases hden0 : B + d * L = 0
  · have hLp : 0 < L := by
      by_contra hn
      have hL0 : L = 0 := le_antisymm (le_of_not_gt hn) hL
      have hB0 : B = 0 := by simpa only [hL0, mul_zero, add_zero] using hden0
      exact hzero ⟨hL0, hB0⟩
    have hLpR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLp
    have hdenR : (B : ℝ) + (d : ℝ) * (L : ℝ) = 0 := by exact_mod_cast hden0
    have hpow := Real.rpow_pos_of_pos hLpR ((r : ℝ) / (k : ℝ))
    have hnum : (c : ℝ) + (e : ℝ) * (L : ℝ) ≤ 0 := by
      apply (mul_le_mul_iff_right₀ hpow).mp
      nlinarith only [hleft, hdenR]
    have hem := mul_nonneg heR hLpR.le
    have hc0 : (c : ℝ) = 0 := le_antisymm (by linarith only [hnum, hem]) hcR
    have heL0 : (e : ℝ) * (L : ℝ) = 0 :=
      le_antisymm (by linarith only [hnum, hc0]) hem
    have he0 : (e : ℝ) = 0 := (mul_eq_zero.mp heL0).resolve_right hLpR.ne'
    have hdy := mul_le_mul_of_nonneg_left hy.1 hdR
    unfold plainValue
    rw [hc0, he0]
    nlinarith only [hdy, hdenR]
  have hdenR0 : (B : ℝ) + (d : ℝ) * (L : ℝ) ≠ 0 := by exact_mod_cast hden0
  have hnum0 : 0 ≤ ((c : ℝ) + (e : ℝ) * (L : ℝ)) *
      (L : ℝ) ^ ((r : ℝ) / (k : ℝ)) :=
    mul_nonneg (add_nonneg hcR (mul_nonneg heR hLR)) (Real.rpow_nonneg hLR _)
  have hQL : 0 < (B : ℝ) + (d : ℝ) * (L : ℝ) :=
    lt_of_le_of_ne (hnum0.trans hleft) (Ne.symm hdenR0)
  have hQ : ∀ z ∈ Set.Icc (L : ℝ) (H : ℝ), 0 < (B : ℝ) + (d : ℝ) * z := by
    intro z hz
    have hm := mul_le_mul_of_nonneg_left hz.1 hdR
    linarith only [hQL, hm]
  have ha : 0 ≤ coefA r d e := mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hd) he
  have haR : (0 : ℝ) ≤ (coefA r d e : ℝ) := by exact_mod_cast ha
  have hFleft : ratioValue k r c d e B (L : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (hQ _ ⟨le_rfl, hLHR⟩)).mpr
    simpa only [one_mul] using hleft
  have hFright : ratioValue k r c d e B (H : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (hQ _ ⟨hLHR, le_rfl⟩)).mpr
    simpa only [one_mul] using hright
  have hF : ratioValue k r c d e B y ≤ 1 := by
    apply ratio_le_of_downward hk hr hL hLH ha hQ hFleft hFright ?_ hy
    intro z hz hW hv
    have hz0 : 0 < z := hLR.trans_lt hz.1
    have hmul := mul_nonneg haR hz0.le
    have hbR : (coefB k r c d e B : ℝ) < 0 := by nlinarith only [hv, hmul]
    have hgEq : (coefG r c B : ℝ) =
        z * (-(coefA r d e : ℝ) * z - (coefB k r c d e B : ℝ)) := by
      nlinarith only [hW]
    have hinner : 0 < -(coefA r d e : ℝ) * z - (coefB k r c d e B : ℝ) := by
      nlinarith only [hv, hmul]
    have hgR : 0 < (coefG r c B : ℝ) := by rw [hgEq]; exact mul_pos hz0 hinner
    have hflags : coefB k r c d e B < 0 ∧ 0 < coefG r c B := by
      constructor
      · exact_mod_cast hbR
      · exact_mod_cast hgR
    by_cases ha0 : coefA r d e = 0
    · have ha0R : (coefA r d e : ℝ) = 0 := by exact_mod_cast ha0
      have heq : z = ((coefG r c B / (-coefB k r c d e B) : ℚ) : ℝ) := by
        push_cast
        apply (eq_div_iff (neg_ne_zero.mpr hbR.ne)).mpr
        nlinarith only [hW, ha0R]
      have hcan : candidateOK k r c d e L H B 0
          (qr (coefG r c B / (-coefB k r c d e B))) = true := by
        simpa [hpoint, hzero, hden0, hflags, ha0] using hrest
      have hinside : (L : ℝ) < qe 0 (qr (coefG r c B / (-coefB k r c d e B))) ∧
          qe 0 (qr (coefG r c B / (-coefB k r c d e B))) < (H : ℝ) := by
        simpa only [qe_rat, ← heq] using (And.intro hz.1 hz.2)
      have hp := pointOK_sound hk (by norm_num : (0 : ℚ) ≤ 0)
        (candidateOK_inside (by norm_num) hinside hcan)
      rw [qe_rat, ← heq] at hp
      apply (div_le_iff₀ (hQ z ⟨hz.1.le, hz.2.le⟩)).mpr
      simpa only [one_mul] using hp
    · have hap : (0 : ℝ) < (coefA r d e : ℝ) :=
        lt_of_le_of_ne haR (Ne.symm (by exact_mod_cast ha0))
      let J : ℚ := (coefB k r c d e B) ^ 2 - 4 * coefA r d e * coefG r c B
      have hm : 4 * (coefA r d e : ℝ) *
          ((coefA r d e : ℝ) * z ^ 2 + (coefB k r c d e B : ℝ) * z +
            (coefG r c B : ℝ)) = 0 := by rw [hW, mul_zero]
      have hJsq : (J : ℝ) =
          (2 * (coefA r d e : ℝ) * z + (coefB k r c d e B : ℝ)) ^ 2 := by
        dsimp only [J]
        push_cast
        nlinarith only [hm]
      have hJposR : (0 : ℝ) < (J : ℝ) := by
        rw [hJsq]
        exact sq_pos_of_ne_zero hv.ne
      have hJpos : 0 < J := by exact_mod_cast hJposR
      have hroot : Real.sqrt (J : ℝ) =
          -(2 * (coefA r d e : ℝ) * z + (coefB k r c d e B : ℝ)) := by
        rw [hJsq, Real.sqrt_sq_eq_abs, abs_of_neg hv]
      let q : Quad := ⟨-coefB k r c d e B / (2 * coefA r d e),
        -1 / (2 * coefA r d e)⟩
      have heval : qe J q = z := by
        dsimp only [qe, q]
        push_cast
        rw [hroot]
        field_simp [hap.ne']; ring
      have hcan : candidateOK k r c d e L H B J q = true := by
        simpa [hpoint, hzero, hden0, hflags, ha0, J, q, hJpos] using hrest
      have hinside : (L : ℝ) < qe J q ∧ qe J q < (H : ℝ) := by
        simpa only [heval] using (And.intro hz.1 hz.2)
      have hp := pointOK_sound hk hJpos.le (candidateOK_inside hJpos.le hinside hcan)
      rw [heval] at hp
      apply (div_le_iff₀ (hQ z ⟨hz.1.le, hz.2.le⟩)).mpr
      simpa only [one_mul] using hp
  have hp := (div_le_iff₀ (hQ y hy)).mp hF
  unfold plainValue
  linarith only [hp]

private theorem capped_eq_low (k r : ℕ) (c d e : ℚ) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : cappedValue k r c d e y = plainValue k r c d e y := by
  have ht : 0 ≤ (r : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg k)
  have hp : y ^ (1 + (r : ℝ) / (k : ℝ)) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hy0 hy1 (show (0 : ℝ) ≤ 1 + (r : ℝ) / (k : ℝ) by linarith)
  unfold cappedValue plainValue
  rw [min_eq_right hp, Real.rpow_add_of_nonneg hy0 (by norm_num) ht, Real.rpow_one]
  ring

private theorem capped_eq_high (k r : ℕ) (c d e : ℚ) {y : ℝ}
    (hy1 : 1 ≤ y) : cappedValue k r c d e y = plainValue k r c d 0 y + (e : ℝ) := by
  have ht : 0 ≤ (r : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg k)
  have hp : 1 ≤ y ^ (1 + (r : ℝ) / (k : ℝ)) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
      hy1 (show (0 : ℝ) ≤ 1 + (r : ℝ) / (k : ℝ) by linarith)
  unfold cappedValue plainValue
  rw [min_eq_left hp]
  simp only [Rat.cast_zero, zero_mul, add_zero, mul_one]

/-- The capped test pays both closed pieces, with a signed shifted bound above one. -/
theorem cappedCheck_sound {k r : ℕ} {c d e L H B : ℚ}
    (h : cappedCheck k r c d e L H B = true) {y : ℝ}
    (hy : (L : ℝ) ≤ y ∧ y ≤ (H : ℝ)) : cappedValue k r c d e y ≤ (B : ℝ) := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hg, hbody⟩
  have hguards : 0 < r ∧ r < k ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ L ∧ L ≤ H := by
    simpa only [scalarGuards, decide_eq_true_eq] using hg
  have hL : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hguards.2.2.2.2.2.1
  have hy0 := hL.trans hy.1
  by_cases hH : H ≤ 1
  · have hcheck : plainCheck k r c d e L H B = true := by simpa [hH] using hbody
    have hy1 : y ≤ 1 := hy.2.trans (by exact_mod_cast hH)
    rw [capped_eq_low k r c d e hy0 hy1]
    exact plainCheck_sound hcheck hy
  by_cases hL1 : 1 ≤ L
  · have hcheck : plainCheck k r c d 0 L H (B - e) = true := by
      simpa [hH, hL1] using hbody
    have hy1 : 1 ≤ y := (show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast hL1).trans hy.1
    have hp := plainCheck_sound hcheck hy
    rw [capped_eq_high k r c d e hy1]
    push_cast at hp
    linarith only [hp]
  have hchecks : plainCheck k r c d e L 1 B = true ∧
      plainCheck k r c d 0 1 H (B - e) = true := by
    simpa only [hH, hL1, ite_false, Bool.and_eq_true] using hbody
  by_cases hy1 : y ≤ 1
  · rw [capped_eq_low k r c d e hy0 hy1]
    exact plainCheck_sound hchecks.1 ⟨hy.1, by simpa using hy1⟩
  · have hp := plainCheck_sound hchecks.2
      ⟨show ((1 : ℚ) : ℝ) ≤ y by simpa only [Rat.cast_one] using le_of_not_ge hy1, hy.2⟩
    rw [capped_eq_high k r c d e (le_of_not_ge hy1)]
    push_cast at hp
    linarith only [hp]

private theorem request_sound (R : ScalarRequest) (h : R.check = true) {y : ℝ}
    (hy : (R.lo : ℝ) ≤ y ∧ y ≤ (R.hi : ℝ)) : R.value y ≤ (R.bound : ℝ) := by
  cases hm : R.mode with
  | plain =>
    simp only [ScalarRequest.check, hm] at h
    simpa only [ScalarRequest.value, hm] using plainCheck_sound h hy
  | capped =>
    simp only [ScalarRequest.check, hm] at h
    simpa only [ScalarRequest.value, hm] using cappedCheck_sound h hy

private theorem getD_mem {α : Type*} (xs : List α) (fallback : α) (i : ℕ)
    (hi : i < xs.length) : xs.getD i fallback ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rw [List.getD_cons_zero]; exact List.mem_cons_self
    | succ i =>
      rw [List.getD_cons_succ]
      exact List.mem_cons_of_mem _ (ih i (Nat.lt_of_succ_lt_succ hi))

private theorem sum_getD {α : Type*} (xs : List α) (fallback : α) (f : α → ℚ) :
    (xs.map f).sum = ∑ i ∈ Finset.range xs.length, f (xs.getD i fallback) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]
    ring

private theorem le_maximum {xs : List ℚ} {a : ℚ} (h : a ∈ xs) : a ≤ maximum xs := by
  induction xs generalizing a with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      have ha := List.mem_singleton.mp h
      subst a
      exact le_rfl
    | cons y ys =>
      rcases List.mem_cons.mp h with hx | ht
      · subst a
        exact le_max_left _ _
      · exact (ih ht).trans (le_max_right _ _)

private theorem branch_sound (B : Branch) (h : B.check = true) (y : ℕ → ℝ)
    (hy : ∀ j, j < B.requests.length →
      ((B.request j).lo : ℝ) ≤ y j ∧ y j ≤ ((B.request j).hi : ℝ)) :
    B.value y ≤ (B.bound : ℝ) := by
  have hsum : (∑ j ∈ Finset.range B.requests.length, (B.request j).value (y j)) ≤
      ∑ j ∈ Finset.range B.requests.length, ((B.request j).bound : ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hm : B.request j ∈ B.requests := getD_mem _ _ _ hj'
    have ht : (B.request j).check = true := (List.all_eq_true.mp h) _ hm
    exact request_sound _ ht (hy j hj')
  have heq : (∑ j ∈ Finset.range B.requests.length, ((B.request j).bound : ℝ)) =
      ((B.requests.map ScalarRequest.bound).sum : ℝ) := by
    exact_mod_cast (sum_getD B.requests default ScalarRequest.bound).symm
  unfold Branch.value Branch.bound
  rw [Rat.cast_add, ← heq]
  linarith only [hsum]

/-- Every permitted choice of column alternatives and scalar arguments satisfies the checked row. -/
theorem Row.check_sound {R : Row} (h : R.check = true) (choose : ℕ → ℕ)
    (hchoose : ∀ i, i < R.columns.length → choose i < (R.column i).branches.length)
    (y : ℕ → ℕ → ℝ)
    (hy : ∀ i, i < R.columns.length → ∀ j,
      j < ((R.column i).branch (choose i)).requests.length →
      ((((R.column i).branch (choose i)).request j).lo : ℝ) ≤ y i j ∧
        y i j ≤ ((((R.column i).branch (choose i)).request j).hi : ℝ)) :
    R.value choose y < (R.target : ℝ) := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hcols, hbudget⟩
  have hbudget' : R.fee + (R.columns.map Column.bound).sum < R.target :=
    of_decide_eq_true hbudget
  have hsum : (∑ i ∈ Finset.range R.columns.length,
      ((R.column i).branch (choose i)).value (y i)) ≤
      ∑ i ∈ Finset.range R.columns.length, ((R.column i).bound : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hcm : R.column i ∈ R.columns := getD_mem _ _ _ hi'
    have hc : (R.column i).check = true := (List.all_eq_true.mp hcols) _ hcm
    have hbm : (R.column i).branch (choose i) ∈ (R.column i).branches :=
      getD_mem _ _ _ (hchoose i hi')
    have hb : ((R.column i).branch (choose i)).check = true :=
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2) _ hbm
    have hp := branch_sound _ hb (y i) (hy i hi')
    have hbound : ((R.column i).branch (choose i)).bound ≤ (R.column i).bound :=
      by
        unfold Column.bound
        apply le_maximum
        exact List.mem_map.mpr ⟨_, hbm, rfl⟩
    exact hp.trans (by exact_mod_cast hbound)
  have heq : (∑ i ∈ Finset.range R.columns.length, ((R.column i).bound : ℝ)) =
      ((R.columns.map Column.bound).sum : ℝ) := by
    exact_mod_cast (sum_getD R.columns default Column.bound).symm
  have htotal : R.value choose y ≤ (R.fee : ℝ) + ((R.columns.map Column.bound).sum : ℝ) := by
    unfold Row.value
    rw [← heq]
    linarith only [hsum]
  exact htotal.trans_lt (by exact_mod_cast hbudget')

end HlawkaSchatten.AboveExponent.Checks.Support
