module

public import HlawkaSchatten.AboveExponent.UpperRay.CurvatureUnitGeometry
public import HlawkaSchatten.AboveExponent.UpperRay.MemberDiagonalV2
public import HlawkaSchatten.AboveExponent.UpperRay.OffDiagonalCurvatureV3
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnActualBasics
public import HlawkaSchatten.AboveExponent.Comparison.SkewSupport

/-! Original Q7 member curvature as the literal actual normSupportDefect and raw projection errors. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set

private theorem member_cyclic_sum (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ m, f m) = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

private theorem member_scale_sq {n : ℝ} (hn : n ≠ 0) (F c0 c1 x y z : ℝ) :
    ((c0 * (n * x) ^ 2 + c1 * ((n * y) ^ 2 + (n * z) ^ 2)) / n) * F =
      n * (F * (c0 * x ^ 2 + c1 * (y ^ 2 + z ^ 2))) := by
  field_simp [hn]
  <;> ring

theorem member_actual_normSupport_curvature {p tau : ℝ} (hp : (17 / 4 : ℝ) ≤ p)
    (ht : tau ∈ Icc (1 / 2 : ℝ) 2) (hmax : cyclicRatio p tau = cyclicConstant p)
    (X : SharpTriple p) (i : Fin 3) (hdiag : X.inputUnit i i ≤ 0)
    (hfloor : ∀ m, m ≠ i → (5 / 8 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) ≤ X.inputUnit i m) :
    let E := projectionInputError X.inputs (fun j => lpNorm p (X.inputs j))
      (1 / cyclicA p tau) (tau / cyclicA p tau)
    let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
    ((169 / 500 : ℝ) * (E i i) ^ 2 +
      (21 / 20 : ℝ) * ((E i (projectionNext i)) ^ 2 + (E i (projectionPrev i)) ^ 2)) /
      lpNorm p (X.inputs i) ≤
        (2 - 1 / cyclicConstant p) * normSupportDefect p (X.inputs i) (cyclicReference p tau i) / F := by
  let U := fun m => X.inputUnit i m
  let V := projectionStar (1 / cyclicA p tau) (tau / cyclicA p tau) i
  let n := lpNorm p (X.inputs i)
  let A := 2 - 1 / cyclicConstant p
  let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
  have hp0 : 0 < p := by linarith only [hp]
  have hp2 : 2 < p := by linarith only [hp]
  have hs0 : p - 1 ≠ 0 := by linarith only [hp]
  have hi := cyclic_maximizer_interval hp ht hmax
  have hti : tau ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith only [hi.1], hi.2⟩
  have href := cyclicReference_norms hp2 hti
  have hRefPos : 0 < lpNorm p (cyclicReference p tau i) := by
    rw [href.2.2.2.2.2.1 i]
    exact href.2.1
  have heV : (fun m => cyclicReference p tau i m / lpNorm p (cyclicReference p tau i)) = V :=
    funext (fun m => curvature_reference_input_unit hp hti i m)
  have hU : powerSum p U = 1 := curvature_normalized_power_sum hp0 (X.inputs i) (X.input_pos i)
  have hV : powerSum p V = 1 := by
    have h := curvature_normalized_power_sum hp0 (cyclicReference p tau i) hRefPos
    rwa [heV] at h
  have hdefect : normSupportDefect p (X.inputs i) (cyclicReference p tau i) =
      n * (1 - powerPair p V U) := by
    have h := normSupportDefect_eq_normalized hp2 (X.inputs i) (cyclicReference p tau i)
      (X.input_pos i) hRefPos
    rw [heV] at h
    exact h
  have hF := curvature_scale_bounds hp
  have hD : (169 / 500 : ℝ) * F ≤ A * powerRemainder p (U i) (V i) := by
    have h := member_diagonal_curvature hp ht hmax (neg_nonneg.mpr hdiag)
    have he := curvature_powerRemainder_neg_neg p (-(U i)) (tau / cyclicA p tau)
    simp only [neg_neg] at he
    simp only [V, projectionStar, ite_true]
    rw [he]
    dsimp only [F, A, U]
    nlinarith only [h]
  have hO (m : Fin 3) (hm : m ≠ i) :
      (21 / 20 : ℝ) * F ≤ A * powerRemainder p (U m) (V m) := by
    have he : (13 / 4 : ℝ) / (p - 1) = 13 / (4 * (p - 1)) := by
      field_simp [hs0] <;> ring
    have hx : (5 / 8 : ℝ) ^ (13 / (4 * (p - 1))) ≤ X.inputUnit i m := by
      rw [← he]
      exact hfloor m hm
    have h := member_off_diagonal_curvature hp ht hmax hx
    simp only [V, projectionStar, if_neg hm]
    change (21 / 20 : ℝ) * F ≤ A * powerRemainder p (U m) (1 / cyclicA p tau)
    dsimp only [F, A, U]
    nlinarith only [h, hF.2]
  have hn : projectionNext i ≠ i := by fin_cases i <;> decide
  have hprev : projectionPrev i ≠ i := by fin_cases i <;> decide
  have hsum := sum_powerRemainder_eq_unitDefect hp2 U V hU hV
  rw [member_cyclic_sum (fun m => powerRemainder p (U m) (V m) * (U m - V m) ^ 2) i] at hsum
  have hsumA := congrArg (fun z : ℝ => A * z) hsum
  have hDsq := mul_le_mul_of_nonneg_right hD (sq_nonneg (U i - V i))
  have hNsq := mul_le_mul_of_nonneg_right (hO (projectionNext i) hn)
    (sq_nonneg (U (projectionNext i) - V (projectionNext i)))
  have hPsq := mul_le_mul_of_nonneg_right (hO (projectionPrev i) hprev)
    (sq_nonneg (U (projectionPrev i) - V (projectionPrev i)))
  have hunit : F * ((169 / 500 : ℝ) * (U i - V i) ^ 2 +
      (21 / 20 : ℝ) * ((U (projectionNext i) - V (projectionNext i)) ^ 2 +
        (U (projectionPrev i) - V (projectionPrev i)) ^ 2)) ≤ A * (1 - powerPair p V U) := by
    nlinarith only [hDsq, hNsq, hPsq, hsumA]
  have hE (m : Fin 3) : projectionInputError X.inputs (fun j => lpNorm p (X.inputs j))
      (1 / cyclicA p tau) (tau / cyclicA p tau) i m = n * (U m - V m) := by
    dsimp only [projectionInputError, n, U, V, SharpTriple.inputUnit]
    field_simp [(X.input_pos i).ne'] <;> ring
  change (_ / n) ≤ A * normSupportDefect p (X.inputs i) (cyclicReference p tau i) / F
  apply (le_div_iff₀ hF.1).mpr
  rw [hdefect, hE i, hE (projectionNext i), hE (projectionPrev i)]
  have hscaled := mul_le_mul_of_nonneg_left hunit (X.input_pos i).le
  have hn0 : n ≠ 0 := (X.input_pos i).ne'
  rw [member_scale_sq hn0]
  nlinarith only [hscaled]

end HlawkaSchatten.AboveExponent.UpperRay
