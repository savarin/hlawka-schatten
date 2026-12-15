module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith

/-! Positive-domain inverse powers used in the original Q7 short-pair convexity argument. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem convex_negative_rpow {r : ℝ} (hr : r ≤ 0) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ r) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => y ^ r) (r * x ^ (r - 1)) x := by
    convert! (hasDerivAt_id x).rpow_const (Or.inl hx.ne') using 1 <;>
      simp only [id_eq, one_mul]
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi (0 : ℝ))
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : 0 < x := interior_subset hx
    have hy' : 0 < y := interior_subset hy
    rw [(hd x hx').deriv, (hd y hy').deriv]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx' hxy (by linarith : r - 1 ≤ 0)) hr

theorem convex_negative_power_of_concave {S : Set ℝ} {f : ℝ → ℝ} {r : ℝ}
    (hf : ConcaveOn ℝ S f) (hfpos : ∀ x ∈ S, 0 < f x) (hr : r ≤ 0) :
    ConvexOn ℝ S (fun x => (f x) ^ r) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hinner := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hinner ⊢
  have hpos : 0 < a * f x + b * f y := by
    by_cases haz : a = 0
    · have hb1 : b = 1 := by linarith only [haz, hab]
      rw [haz, zero_mul, zero_add, hb1, one_mul]
      exact hfpos y hy
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
      exact add_pos_of_pos_of_nonneg (mul_pos ha' (hfpos x hx)) (mul_nonneg hb (hfpos y hy).le)
  have houter := (convex_negative_rpow hr).2 (hfpos x hx) (hfpos y hy) ha hb hab
  simp only [smul_eq_mul] at houter
  exact (Real.rpow_le_rpow_of_nonpos hpos hinner hr).trans houter

theorem negative_power_monotone_of_antitone {S : Set ℝ} {f : ℝ → ℝ} {r : ℝ}
    (hf : AntitoneOn f S) (hfpos : ∀ x ∈ S, 0 < f x) (hr : r ≤ 0) :
    MonotoneOn (fun x => (f x) ^ r) S := by
  intro x hx y hy hxy
  exact Real.rpow_le_rpow_of_nonpos (hfpos y hy) (hf hx hy hxy) hr

end HlawkaSchatten.AboveExponent.UpperRay
