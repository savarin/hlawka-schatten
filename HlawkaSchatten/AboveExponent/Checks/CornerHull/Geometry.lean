/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.CornerHull.IntegerCheck
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology

/-! Bounded polyhedra from feasible triple intersections. Source draft, not yet elaborated. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.CornerHull
open Set Finset
abbrev R3 := Fin 3 → ℝ

noncomputable def Z3.real (v : Z3) : R3 := ![(v.x:ℝ),(v.y:ℝ),(v.z:ℝ)]
noncomputable def QPoint.real (v : QPoint) : R3 :=
  ![(v.num.x:ℝ)/(v.den.x:ℝ),(v.num.y:ℝ)/(v.den.y:ℝ),(v.num.z:ℝ)/(v.den.z:ℝ)]
noncomputable def linear (r : Row) (x : R3) : ℝ :=
  (r.normal.x:ℝ)*x 0 + (r.normal.y:ℝ)*x 1 + (r.normal.z:ℝ)*x 2
def poly (rows : List Row) : Set R3 := {x | ∀r∈rows,(r.bound:ℝ)≤linear r x}

/-- Exactly the first six rows, in coordinate lower/upper order. No auxiliary Farkas premise. -/
def AxisCaps (a b c d e f : Row) : Prop :=
  (0<a.normal.x ∧ a.normal.y=0 ∧ a.normal.z=0) ∧
  (b.normal.x<0 ∧ b.normal.y=0 ∧ b.normal.z=0) ∧
  (0<c.normal.y ∧ c.normal.x=0 ∧ c.normal.z=0) ∧
  (d.normal.y<0 ∧ d.normal.x=0 ∧ d.normal.z=0) ∧
  (0<e.normal.z ∧ e.normal.x=0 ∧ e.normal.y=0) ∧
  (f.normal.z<0 ∧ f.normal.x=0 ∧ f.normal.y=0)
def CapCert (rows : List Row) : Prop :=
  ∃a b c d e f rest, rows=a::b::c::d::e::f::rest ∧ AxisCaps a b c d e f

theorem linear_add (r : Row) (x y : R3) : linear r (x+y)=linear r x+linear r y := by
  simp [linear]; ring
theorem linear_sub (r : Row) (x y : R3) : linear r (x-y)=linear r x-linear r y := by
  simp [linear]; ring
theorem linear_smul (r : Row) (t : ℝ) (x : R3) : linear r (t • x)=t*linear r x := by
  simp [linear]; ring

theorem poly_closed (rows : List Row) : IsClosed (poly rows) := by
  have h : poly rows = ⋂r∈rows,{x : R3 | (r.bound:ℝ)≤linear r x} := by
    ext x; simp [poly]
  rw [h]
  exact isClosed_iInter fun r => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by unfold linear; fun_prop)
theorem poly_convex (rows : List Row) : Convex ℝ (poly rows) := by
  intro x hx y hy a b ha hb hab r hr
  have hx' := hx r hr
  have hy' := hy r hr
  rw [linear_add,linear_smul,linear_smul]
  calc
    (r.bound:ℝ) = a*(r.bound:ℝ)+b*(r.bound:ℝ) := by rw [←add_mul,hab,one_mul]
    _ ≤ a*linear r x+b*linear r y := add_le_add
      (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

theorem poly_compact (rows : List Row) (hc : CapCert rows) : IsCompact (poly rows) := by
  obtain ⟨a,b,c,d,e,f,rest,rfl,hcap⟩ := hc
  rcases hcap with ⟨ha,hb,hc,hd,he,hf⟩
  let lo : R3 := ![(a.bound:ℝ)/a.normal.x,(c.bound:ℝ)/c.normal.y,(e.bound:ℝ)/e.normal.z]
  let hi : R3 := ![(b.bound:ℝ)/b.normal.x,(d.bound:ℝ)/d.normal.y,(f.bound:ℝ)/f.normal.z]
  apply (isCompact_Icc (a:=lo) (b:=hi)).of_isClosed_subset (poly_closed _) 
  intro x hx
  have h0 := hx a (by simp)
  have h1 := hx b (by simp)
  have h2 := hx c (by simp)
  have h3 := hx d (by simp)
  have h4 := hx e (by simp)
  have h5 := hx f (by simp)
  simp only [linear,ha.2.1,ha.2.2,hb.2.1,hb.2.2,hc.2.1,hc.2.2,
    hd.2.1,hd.2.2,he.2.1,he.2.2,hf.2.1,hf.2.2,
    Int.cast_zero,zero_mul,zero_add,add_zero] at h0 h1 h2 h3 h4 h5
  constructor <;> intro j <;> fin_cases j <;> dsimp [lo,hi]
  · exact (div_le_iff₀ (by exact_mod_cast ha.1)).2 (by simpa [mul_comm] using h0)
  · exact (div_le_iff₀ (by exact_mod_cast hc.1)).2 (by simpa [mul_comm] using h2)
  · exact (div_le_iff₀ (by exact_mod_cast he.1)).2 (by simpa [mul_comm] using h4)
  · exact (le_div_iff_of_neg (by exact_mod_cast hb.1)).2 (by simpa [mul_comm] using h1)
  · exact (le_div_iff_of_neg (by exact_mod_cast hd.1)).2 (by simpa [mul_comm] using h3)
  · exact (le_div_iff_of_neg (by exact_mod_cast hf.1)).2 (by simpa [mul_comm] using h5)

private theorem small_step (rows : List Row) (x d : R3) (hx : x∈poly rows)
    (ht : ∀r∈rows,linear r x=(r.bound:ℝ) → linear r d=0) :
    ∃ε : ℝ,0<ε ∧ ∀r∈rows,ε*|linear r d|≤linear r x-r.bound := by
  revert hx ht
  induction rows with
  | nil => intro _ _; exact ⟨1,by norm_num,by simp⟩
  | cons r rows ih =>
    intro hx ht
    obtain ⟨ε,hε,hrest⟩ := ih (fun s hs => hx s (by simp [hs]))
      (fun s hs => ht s (by simp [hs]))
    have hr : (r.bound:ℝ)≤linear r x := hx r (by simp)
    have hδ : ∃δ : ℝ,0<δ ∧ δ*|linear r d|≤linear r x-r.bound := by
      by_cases heq : linear r x=(r.bound:ℝ)
      · exact ⟨1,by norm_num,by simp [ht r (by simp) heq,heq]⟩
      · have hs : 0<linear r x-r.bound :=
          sub_pos.mpr ((lt_or_eq_of_le hr).resolve_right (Ne.symm heq))
        refine ⟨(linear r x-r.bound)/(|linear r d|+1),div_pos hs (by positivity),?_⟩
        have hm : |linear r d|≤|linear r d|+1 := by linarith
        calc
          _ ≤ ((linear r x-r.bound)/(|linear r d|+1))*(|linear r d|+1) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
          _ = _ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨δ,hδ,hhead⟩ := hδ
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)) hhead
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)) (hrest s hs)

/-- At an extreme point, the tight rows detect every nonzero direction. -/
theorem active_detects (rows : List Row) (x : R3) (hx : x∈(poly rows).extremePoints ℝ)
    (d : R3) (hd : d≠0) :
    ∃r∈rows,linear r x=(r.bound:ℝ) ∧ linear r d≠0 := by
  classical
  by_contra hn
  have ht : ∀r∈rows,linear r x=(r.bound:ℝ) → linear r d=0 := by
    intro r hr hxr
    by_contra hrd
    exact hn ⟨r,hr,hxr,hrd⟩
  obtain ⟨ε,hε,he⟩ := small_step rows x d hx.1 ht
  have hp : x+ε•d∈poly rows := by
    intro r hr
    rw [linear_add,linear_smul]
    have hh := he r hr
    have hm := mul_le_mul_of_nonneg_left (neg_abs_le (linear r d)) hε.le
    linarith
  have hm : x-ε•d∈poly rows := by
    intro r hr
    rw [linear_sub,linear_smul]
    have hh := he r hr
    have hh' := mul_le_mul_of_nonneg_left (le_abs_self (linear r d)) hε.le
    linarith
  have heq : x+ε•d=x :=
    ((mem_extremePoints.mp hx).2 _ hp _ hm (mem_openSegment_add_sub x (ε•d))).1
  have hz : d=0 := by
    funext j
    have hh := congrFun heq j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
    have : ε*d j=0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hε.ne'
  exact hd hz

theorem determinant_real (a b c : Row) :
    (determinant a b c:ℝ)=linear c (a.normal.cross b.normal).real := by
  simp [determinant,linear,Z3.real,Z3.cross,Z3.dot]
  ring

/-- Three explicit directions produce independent active walls, without a rank-selection lemma. -/
theorem extreme_active_triple (rows : List Row) (x : R3)
    (hx : x∈(poly rows).extremePoints ℝ) :
    ∃a∈rows,∃b∈rows,∃c∈rows,determinant a b c≠0 ∧
      linear a x=(a.bound:ℝ) ∧ linear b x=(b.bound:ℝ) ∧ linear c x=(c.bound:ℝ) := by
  obtain ⟨a,ha,hax,ha0⟩ := active_detects rows x hx (![1,0,0]:R3)
    (by intro he; have := congrFun he 0; norm_num at this)
  have ha' : (a.normal.x:ℝ)≠0 := by simpa [linear] using ha0
  let d : R3 := ![-(a.normal.y:ℝ),(a.normal.x:ℝ),0]
  have hd : d≠0 := by intro h; exact ha' (by simpa [d] using congrFun h 1)
  obtain ⟨b,hb,hbx,hbd⟩ := active_detects rows x hx d hd
  have hcross : (a.normal.cross b.normal).real≠0 := by
    intro he
    have hz := congrFun he 2
    apply hbd
    simp [Z3.real,Z3.cross] at hz
    simp only [linear,d,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    nlinarith
  obtain ⟨c,hc,hcx,hcd⟩ := active_detects rows x hx (a.normal.cross b.normal).real hcross
  refine ⟨a,ha,b,hb,c,hc,?_,hax,hbx,hcx⟩
  intro hzero
  apply hcd
  rw [←determinant_real,hzero,Int.cast_zero]

theorem cramer_identity (a b c : Row) (x : R3) (j : Fin 3) :
    (determinant a b c:ℝ)*x j =
      linear a x*(b.normal.cross c.normal).real j +
      linear b x*(c.normal.cross a.normal).real j +
      linear c x*(a.normal.cross b.normal).real j := by
  fin_cases j <;> simp [linear,determinant,Z3.dot,Z3.cross,Z3.real] <;> ring
theorem numerator_active (a b c : Row) (x : R3)
    (ha : linear a x=(a.bound:ℝ)) (hb : linear b x=(b.bound:ℝ))
    (hc : linear c x=(c.bound:ℝ)) (j : Fin 3) :
    (numerator a b c).real j=(determinant a b c:ℝ)*x j := by
  rw [cramer_identity,ha,hb,hc]
  fin_cases j <;> simp [numerator,Z3.real,Z3.add,Z3.smul] <;> ring

private theorem matched_coordinate (D Y n d : ℤ) (x : ℝ) (hD : D≠0) (hd : 0<d)
    (hy : (Y:ℝ)=(D:ℝ)*x) (hm : Y*d=D*n) : x=(n:ℝ)/(d:ℝ) := by
  apply (eq_div_iff (by exact_mod_cast hd.ne')).2
  apply mul_left_cancel₀ (show (D:ℝ)≠0 by exact_mod_cast hD)
  calc
    (D:ℝ)*(x*(d:ℝ)) = (Y:ℝ)*(d:ℝ) := by rw [hy]; ring
    _ = (D:ℝ)*(n:ℝ) := by exact_mod_cast hm

theorem checked_extreme_is_listed (rows : List Row) (points : List QPoint)
    (hc : cornerCheck rows points=true) (x : R3)
    (hx : x∈(poly rows).extremePoints ℝ) : ∃v∈points,x=v.real := by
  have hvalid : points.all QPoint.valid=true := (Bool.and_eq_true_iff.mp hc).1
  have htrip := tripleCheck_sound rows points rows (Bool.and_eq_true_iff.mp hc).2
  obtain ⟨a,ha,b,hb,c,hc',hd,hax,hbx,hcx⟩ := extreme_active_triple rows x hx
  have hp := htrip a ha b hb c hc'
  have hy := numerator_active a b c x hax hbx hcx
  simp only [cornerPass,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hp
  rcases hp with (hzero|⟨r,hr,hout⟩)|⟨v,hv,hmatch⟩
  · exact (hd hzero).elim
  · have hout' : determinant a b c *
        (r.normal.dot (numerator a b c)-r.bound*determinant a b c)<0 := of_decide_eq_true hout
    have hnegative : (determinant a b c:ℝ) *
        ((r.normal.dot (numerator a b c):ℤ)-r.bound*determinant a b c)<0 := by
      exact_mod_cast hout'
    have hn := mul_nonneg (sq_nonneg (determinant a b c:ℝ))
      (sub_nonneg.mpr (hx.1 r hr))
    have hy0 := hy 0
    have hy1 := hy 1
    have hy2 := hy 2
    simp only [Z3.real,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hy0 hy1 hy2
    have hident : (determinant a b c:ℝ) *
        ((r.normal.dot (numerator a b c):ℤ)-r.bound*determinant a b c) =
        (determinant a b c:ℝ)^2*(linear r x-r.bound) := by
      simp only [Z3.dot,linear]
      push_cast
      rw [hy0,hy1,hy2]
      ring
    rw [hident] at hnegative
    exact (not_lt_of_ge hn hnegative).elim
  · have hden : 0<v.den.x ∧ 0<v.den.y ∧ 0<v.den.z :=
      of_decide_eq_true (List.all_eq_true.mp hvalid v hv)
    have hmatch' : (numerator a b c).x*v.den.x=determinant a b c*v.num.x ∧
        (numerator a b c).y*v.den.y=determinant a b c*v.num.y ∧
        (numerator a b c).z*v.den.z=determinant a b c*v.num.z := of_decide_eq_true hmatch
    refine ⟨v,hv,?_⟩
    funext j
    fin_cases j
    · exact matched_coordinate _ _ _ _ _ hd hden.1 (by simpa [Z3.real] using hy 0) hmatch'.1
    · exact matched_coordinate _ _ _ _ _ hd hden.2.1 (by simpa [Z3.real] using hy 1) hmatch'.2.1
    · exact matched_coordinate _ _ _ _ _ hd hden.2.2 (by simpa [Z3.real] using hy 2) hmatch'.2.2

theorem checked_mem_convexHull (rows : List Row) (points : List QPoint)
    (hcap : CapCert rows) (hc : cornerCheck rows points=true) (x : R3) (hx : x∈poly rows) :
    x∈convexHull ℝ (range (fun i : Fin points.length => (points.get i).real)) := by
  let V : Fin points.length → R3 := fun i => (points.get i).real
  have hext : (poly rows).extremePoints ℝ ⊆ range V := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := checked_extreme_is_listed rows points hc y hy
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
    exact ⟨i,by simp [V,hi]⟩
  have hcHull : IsClosed (convexHull ℝ (range V)) :=
    (Set.finite_range V).isClosed_convexHull ℝ
  have hin : poly rows ⊆ convexHull ℝ (range V) := by
    rw [←closure_convexHull_extremePoints (poly_compact rows hcap) (poly_convex rows)]
    exact closure_minimal (convexHull_mono hext) hcHull
  exact hin hx

/-- The listed points retain their order and one common vector of convex weights. -/
theorem cover_of_corners (rows : List Row) (points : List QPoint)
    (hcap : CapCert rows) (hc : cornerCheck rows points=true) (x : R3) (hx : x∈poly rows) :
    ∃w : Fin points.length → ℝ,(∀i,0≤w i) ∧ (∑i,w i)=1 ∧
      ∀j : Fin 3,(∑i,w i*(points.get i).real j)=x j := by
  classical
  have hh := checked_mem_convexHull rows points hcap hc x hx
  rw [convexHull_range_eq_exists_affineCombination] at hh
  obtain ⟨s,w,hw,hs,hxw⟩ := hh
  let W : Fin points.length → ℝ := fun i => if i∈s then w i else 0
  have hW : ∀i,0≤W i := by
    intro i
    by_cases hi:i∈s
    · simpa only [W,if_pos hi] using hw i hi
    · simp only [W,if_neg hi,le_refl]
  have hsum : (∑i,W i)=1 := by simpa [W] using hs
  refine ⟨W,hW,hsum,?_⟩
  rw [affineCombination_eq_linear_combination s _ _ hs] at hxw
  intro j
  have hj := congrFun hxw j
  simpa [W,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hj

end HlawkaSchatten.AboveExponent.Checks.CornerHull
