/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic

/-! Integer-only corner tests. This source draft has not yet been elaborated. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.CornerHull

@[ext] structure Z3 where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

def Z3.dot (a b : Z3) : ℤ := a.x*b.x + a.y*b.y + a.z*b.z
def Z3.cross (a b : Z3) : Z3 :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩
def Z3.smul (s : ℤ) (a : Z3) : Z3 := ⟨s*a.x,s*a.y,s*a.z⟩
def Z3.add (a b : Z3) : Z3 := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def Z3.neg (a : Z3) : Z3 := ⟨-a.x,-a.y,-a.z⟩

structure Row where
  normal : Z3
  bound : ℤ
  deriving DecidableEq, Repr

/-- Separate numerators and positive denominators; the checker never normalizes a fraction. -/
structure QPoint where
  num : Z3
  den : Z3
  deriving DecidableEq, Repr

def QPoint.valid (v : QPoint) : Bool := decide (0<v.den.x ∧ 0<v.den.y ∧ 0<v.den.z)
def determinant (a b c : Row) : ℤ := a.normal.dot (b.normal.cross c.normal)
def numerator (a b c : Row) : Z3 :=
  ((b.normal.cross c.normal).smul a.bound).add
    (((c.normal.cross a.normal).smul b.bound).add
      ((a.normal.cross b.normal).smul c.bound))

def outside (d : ℤ) (y : Z3) (r : Row) : Bool :=
  decide (d * (r.normal.dot y - r.bound*d) < 0)
def pointMatch (d : ℤ) (y : Z3) (v : QPoint) : Bool :=
  decide (y.x*v.den.x=d*v.num.x ∧ y.y*v.den.y=d*v.num.y ∧ y.z*v.den.z=d*v.num.z)

/-- A singular triple, an infeasible intersection, or a listed point. -/
def cornerPass (rows : List Row) (points : List QPoint) (a b c : Row) : Bool :=
  let d := determinant a b c
  let y := numerator a b c
  decide (d=0) || rows.any (outside d y) || points.any (pointMatch d y)

def pairCheck (f : Row → Row → Bool) : List Row → Bool
  | [] => true
  | a::as => as.all (f a) && pairCheck f as

def tripleCheck (rows : List Row) (points : List QPoint) : List Row → Bool
  | [] => true
  | a::as => pairCheck (cornerPass rows points a) as && tripleCheck rows points as

/-- Only distinct list positions are checked. No Fin lookup occurs in the computation. -/
def cornerCheck (rows : List Row) (points : List QPoint) : Bool :=
  points.all QPoint.valid && tripleCheck rows points rows

theorem determinant_rotate (a b c : Row) : determinant b c a = determinant a b c := by
  simp only [determinant,Z3.dot,Z3.cross]
  ring
theorem numerator_rotate (a b c : Row) : numerator b c a = numerator a b c := by
  cases a; cases b; cases c
  apply Z3.ext <;> simp [numerator,Z3.add,Z3.smul,Z3.cross] <;> ring
theorem determinant_swap (a b c : Row) : determinant a c b = -determinant a b c := by
  simp only [determinant,Z3.dot,Z3.cross]
  ring
theorem numerator_swap (a b c : Row) : numerator a c b = (numerator a b c).neg := by
  cases a; cases b; cases c
  apply Z3.ext <;> simp [numerator,Z3.add,Z3.smul,Z3.cross,Z3.neg] <;> ring
theorem outside_neg (d : ℤ) (y : Z3) (r : Row) : outside (-d) y.neg r = outside d y r := by
  have h : (-d)*(r.normal.dot y.neg-r.bound*(-d)) = d*(r.normal.dot y-r.bound*d) := by
    simp only [Z3.dot,Z3.neg]; ring
  simp only [outside,h]
theorem pointMatch_neg (d : ℤ) (y : Z3) (v : QPoint) : pointMatch (-d) y.neg v = pointMatch d y v := by
  simp only [pointMatch,Z3.neg,neg_mul,neg_inj]
theorem cornerPass_rotate (rows points) (a b c : Row) :
    cornerPass rows points b c a = cornerPass rows points a b c := by
  simp only [cornerPass,determinant_rotate a b c,numerator_rotate a b c]
theorem cornerPass_swap (rows points) (a b c : Row) :
    cornerPass rows points a c b = cornerPass rows points a b c := by
  have ho : outside (-(determinant a b c)) (numerator a b c).neg =
      outside (determinant a b c) (numerator a b c) :=
    funext fun r => outside_neg _ _ r
  have hm : pointMatch (-(determinant a b c)) (numerator a b c).neg =
      pointMatch (determinant a b c) (numerator a b c) :=
    funext fun v => pointMatch_neg _ _ v
  simp only [cornerPass,determinant_swap a b c,numerator_swap a b c,neg_eq_zero,
    ho,hm]
theorem cornerPass_repeat (rows points) (a b : Row) :
    cornerPass rows points a a b = true ∧ cornerPass rows points a b a = true ∧
      cornerPass rows points b a a = true := by
  have h : determinant a a b = 0 := by simp only [determinant,Z3.dot,Z3.cross]; ring
  have h' : cornerPass rows points a a b = true := by simp [cornerPass,h]
  exact ⟨h',(cornerPass_swap rows points a a b).trans h',
    (cornerPass_rotate rows points b a a).symm.trans h'⟩

private theorem pairCheck_sound (f : Row → Row → Bool)
    (hs : ∀a b,f a b=f b a) (hr : ∀a,f a a=true) (as : List Row)
    (hc : pairCheck f as=true) : ∀a∈as,∀b∈as,f a b=true := by
  revert hc
  induction as with
  | nil => simp
  | cons a as ih =>
    intro hc
    simp only [pairCheck,Bool.and_eq_true_iff] at hc
    intro b hb c hcc
    rcases (List.mem_cons.mp hb).imp_left Eq.symm with rfl|hb
    · rcases (List.mem_cons.mp hcc).imp_left Eq.symm with rfl|hcc
      · exact hr a
      · exact List.all_eq_true.mp hc.1 c hcc
    · rcases (List.mem_cons.mp hcc).imp_left Eq.symm with rfl|hcc
      · rw [hs]; exact List.all_eq_true.mp hc.1 b hb
      · exact ih hc.2 b hb c hcc

/-- The unordered computation supplies the test in every order, including repeated rows. -/
theorem tripleCheck_sound (rows points) (as : List Row)
    (hc : tripleCheck rows points as=true) :
    ∀a∈as,∀b∈as,∀c∈as,cornerPass rows points a b c=true := by
  revert hc
  induction as with
  | nil => simp
  | cons d as ih =>
    intro hc
    simp only [tripleCheck,Bool.and_eq_true_iff] at hc
    have hp := pairCheck_sound (cornerPass rows points d)
      (fun a b => cornerPass_swap rows points d b a)
      (fun a => (cornerPass_repeat rows points a d).2.2) as hc.1
    intro a ha b hb c hcc
    rcases (List.mem_cons.mp ha).imp_left Eq.symm with rfl|ha <;>
      rcases (List.mem_cons.mp hb).imp_left Eq.symm with rfl|hb <;>
      rcases (List.mem_cons.mp hcc).imp_left Eq.symm with rfl|hcc
    · exact (cornerPass_repeat rows points d d).1
    · exact (cornerPass_repeat rows points d c).1
    · exact (cornerPass_repeat rows points d b).2.1
    · exact hp b hb c hcc
    · exact (cornerPass_repeat rows points d a).2.2
    · rw [←cornerPass_rotate rows points a d c]; exact hp c hcc a ha
    · rw [cornerPass_rotate rows points d a b]; exact hp a ha b hb
    · exact ih hc.2 a ha b hb c hcc

end HlawkaSchatten.AboveExponent.Checks.CornerHull
