module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryNegativePowerFactorV3
public import HlawkaSchatten.AboveExponent.UpperRay.EntryNegativeNormBudget
public import HlawkaSchatten.AboveExponent.UpperRay.EntryNegativeCoordinatesV2

/-! Complete original equation12 from the exact equation7 power budget and same physical mass constraints. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem entry_negative_bound {s A x n k u b q w P : ℝ}
    (hs : (13 / 4 : ℝ) ≤ s) (hA : (1361 / 1000 : ℝ) ≤ A)
    (hx : x ∈ Icc (21 / 100 : ℝ) 1) (hn : n ∈ Icc (0 : ℝ) 1)
    (hk : (21 / 100 : ℝ) ≤ k) (hu : 0 ≤ u) (hb : 0 ≤ b) (hq : 0 ≤ q) (hP : 0 < P)
    (hleft : P * q ≤ n * b / A ^ (1 / s) - w)
    (hright : P * q ≤ (119 / 100 : ℝ) * x * w - u * k)
    (hPbudget : (1 / P) ^ s ≤ A / (x + k) ^ s + 1 / (1 + n) ^ s) :
    q ≤ (((119 / 100 : ℝ) * x * b - u * (21 / 100 : ℝ)) /
      ((1 + (119 / 100 : ℝ) * x) * (x + (21 / 100 : ℝ)))) *
      (1 + (((1 + (21 / 100 : ℝ)) / 2) ^ (13 / 4 : ℝ)) /
        (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ) := by
  have hs0 : 0 < s := by linarith only [hs]
  have hAp : 0 < A := by linarith only [hA]
  have hx0 : 0 < x := by linarith only [hx.1]
  have hk0 : 0 ≤ k := by linarith only [hk]
  let B := A ^ (1 / s)
  let tx := (119 / 100 : ℝ) * x
  let a := tx * b
  let delta := n * a / B - u * k
  let G := (a - u * (21 / 100 : ℝ)) / (x + (21 / 100 : ℝ))
  let R := (1 + (((1 + (21 / 100 : ℝ)) / 2) ^ (13 / 4 : ℝ)) /
    (1361 / 1000 : ℝ)) ^ (4 / 13 : ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos hAp _
  have hB1 : 1 ≤ B := Real.one_le_rpow
    (show 1 ≤ A by linarith only [hA]) (one_div_nonneg.mpr hs0.le)
  have hBpower : B ^ s = A := by
    dsimp only [B]
    rw [← Real.rpow_mul hAp.le, one_div_mul_cancel hs0.ne', Real.rpow_one]
  have htx : 0 ≤ tx := mul_nonneg (by norm_num) hx0.le
  have hden : 0 < 1 + tx := by linarith only [htx]
  have hdenP : 0 < (1 + tx) * P := mul_pos hden hP
  have ha : 0 ≤ a := mul_nonneg htx hb
  have helim : q ≤ delta / ((1 + tx) * P) := by
    have h := entry_negative_normalized_eliminate hP htx hleft hright
    convert! h using 1 <;> dsimp only [delta, a, tx, B] <;> ring
  have hd : 0 ≤ delta := by
    have h := (le_div_iff₀ hdenP).mp helim
    exact (mul_nonneg hq hdenP.le).trans h
  have hcoords := entry_negative_coordinate_bounds hx0 (by norm_num : (0 : ℝ) ≤ 21 / 100)
    hk hn.1 hn.2 ha hu hB1 hd (show delta = n * a / B - u * k from rfl)
  change 0 ≤ G ∧ B * delta / (x + k) ≤ G ∧
    delta / (1 + n) ≤ G * ((x + (21 / 100 : ℝ)) / 2) / B at hcoords
  have hbudget := entry_negative_norm_budget hs0 hAp hB hP
    (by linarith only [hx0, hk0] : 0 < x + k)
    (by linarith only [hn.1] : 0 < 1 + n) hd hcoords.1
    (by linarith only [hx.1] : 0 ≤ (x + (21 / 100 : ℝ)) / 2)
    hBpower hPbudget hcoords.2.1 hcoords.2.2
  have hfactor := entry_negative_power_factor hs hA hx
  have hscaled := mul_le_mul_of_nonneg_left hfactor hcoords.1
  have hfixed : delta / P ≤ G * R := hbudget.trans hscaled
  have heDiv : delta / ((1 + tx) * P) = (delta / P) / (1 + tx) := by
    field_simp [hP.ne', hden.ne'] <;> ring
  rw [heDiv] at helim
  have hnormdiv := div_le_div_of_nonneg_right hfixed hden.le
  have hfinal := helim.trans hnormdiv
  have hxN : 0 < x + (21 / 100 : ℝ) := by linarith only [hx.1]
  have he : (G * R) / (1 + tx) =
      ((a - u * (21 / 100 : ℝ)) / ((1 + tx) * (x + (21 / 100 : ℝ)))) * R := by
    dsimp only [G]
    field_simp [hden.ne', hxN.ne'] <;> ring
  rw [he] at hfinal
  exact hfinal

end HlawkaSchatten.AboveExponent.UpperRay
