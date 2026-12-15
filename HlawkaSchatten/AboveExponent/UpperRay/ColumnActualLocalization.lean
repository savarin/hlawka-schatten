module

public import HlawkaSchatten.AboveExponent.UpperRay.ColumnActualBootstrap625
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnActualFinalSign
public import HlawkaSchatten.AboveExponent.UpperRay.ColumnNegativeRefinements

/-! Complete original Q5 actual localization, preserving one signed/permuted attained sharp quartet. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem column_actual_localization {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hhead : ∀ m, 0 ≤ Y.pairUnit m m)
    (hc : ∀ m, (133 / 200 : ℝ) ≤ (Y.pairUnit m m) ^ (p - 1))
    (hu : ∀ i m, i ≠ m → 0 ≤ Y.inputUnit i m)
    (htheta : ∀ m, -Y.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal Y.inputs m)
    (hg : ∀ i m, i ≠ m → -(27 / 50 : ℝ) ≤ Y.pairUnit i m)
    (hoff : ∀ i m, i ≠ m → |Y.pairUnit i m| < (69 / 100 : ℝ)) :
    (∀ m, (6 / 25 : ℝ) < stationarityTotal Y.inputs m) ∧
      (∀ m, Y.inputUnit m m < 0) ∧
      (∀ i m, i ≠ m → (5 / 8 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) < Y.inputUnit i m) ∧
      (∀ m, (116 / 125 : ℝ) < Y.pairUnit m m) ∧
      (∀ i m, i ≠ m → -(11 / 25 : ℝ) ≤ Y.pairUnit i m) ∧
      (∀ i m, i ≠ m → Y.pairUnit i m ≤ (357 / 500 : ℝ) * stationarityTotal Y.inputs m) ∧
      (∀ i m, i ≠ m → |Y.pairUnit i m| < (69 / 100 : ℝ)) ∧
      (∀ m, -Y.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal Y.inputs m) ∧
      ∀ i m, i ≠ m → (2 - sharpReciprocal p) * (Y.inputUnit i m) ^ (p - 1) ≤ 1 := by
  have h565 := column_actual_global565 hp Y hw hhead hc hu hg
  have hH (i m : Fin 3) (him : i ≠ m) := column_actual_H_le_one hp Y hw hhead hu h565.2 i m him
  have h448 (i m : Fin 3) (him : i ≠ m) :=
    column_actual_negative448 hp Y htheta (fun j n hjn => (h565.1 j n hjn).le) hH i m him
  have h625 := column_actual_global625 hp Y hw hhead hu h448 h565.2
  have h440 (i m : Fin 3) (him : i ≠ m) :=
    column_actual_negative440 hp Y htheta (fun j n hjn => (h625.2 j n hjn).le) hH i m him
  have h714 (i m : Fin 3) (him : i ≠ m) :=
    column_actual_rho714 hp Y i m (hw m).le (h625.2 i m him).le
  have h928 (m : Fin 3) := column_actual_head928 hp Y hw hhead h440 h714 m
  have h024 (m : Fin 3) := column_actual_total024 hp Y hw (fun j => (h928 j).le) htheta m
  have hdiag (m : Fin 3) := column_actual_diagonal_negative hp Y hw hhead hu h440 h714
    (fun i n hin => (le_abs_self _).trans (hoff i n hin).le) m
  exact ⟨h024, hdiag, h625.1, h928, h440, h714, hoff, htheta, hH⟩

theorem column_exists_localized_frame {p : ℝ} (hp : (17 / 4 : ℝ) ≤ p) (X : SharpTriple p) :
    ∃ (e : Equiv.Perm (Fin 3)) (sgn : Fin 3 → ℝ) (Y : SharpTriple p),
      (∀ m, sgn m = 1 ∨ sgn m = -1) ∧
      (∀ i m, Y.inputs i m = sgn m * X.inputs i (e m)) ∧
      (∀ i, lpNorm p (Y.inputs i) = lpNorm p (X.inputs i)) ∧
      (∀ i, lpNorm p (stationarityPair Y.inputs i) = lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ m, stationarityTotal Y.inputs m = sgn m * stationarityTotal X.inputs (e m)) ∧
      (∀ m, (6 / 25 : ℝ) < stationarityTotal Y.inputs m) ∧
      (∀ m, Y.inputUnit m m < 0) ∧
      (∀ i m, i ≠ m → (5 / 8 : ℝ) ^ ((13 / 4 : ℝ) / (p - 1)) < Y.inputUnit i m) ∧
      (∀ m, (116 / 125 : ℝ) < Y.pairUnit m m) ∧
      (∀ i m, i ≠ m → -(11 / 25 : ℝ) ≤ Y.pairUnit i m) ∧
      (∀ i m, i ≠ m → Y.pairUnit i m ≤ (357 / 500 : ℝ) * stationarityTotal Y.inputs m) ∧
      (∀ i m, i ≠ m → |Y.pairUnit i m| < (69 / 100 : ℝ)) ∧
      (∀ m, -Y.inputUnit m m ≤ (119 / 100 : ℝ) * stationarityTotal Y.inputs m) ∧
      ∀ i m, i ≠ m → (2 - sharpReciprocal p) * (Y.inputUnit i m) ^ (p - 1) ≤ 1 := by
  obtain ⟨e, sgn, Y, hs, hi, hn, hP, hW, hw, _hl, hh, hoff, hc, _huH, hu, ht, _hupper, hg⟩ :=
    entry_exists_initial_frame hp X
  have hhead (m : Fin 3) : 0 ≤ Y.pairUnit m m :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).le.trans (hh m)
  have hu0 (i m : Fin 3) (him : i ≠ m) : 0 ≤ Y.inputUnit i m := by
    linarith only [hu i m him]
  exact ⟨e, sgn, Y, hs, hi, hn, hP, hW,
    column_actual_localization hp Y hw hhead (fun m => (hc m).le) hu0 ht hg hoff⟩

end HlawkaSchatten.AboveExponent.UpperRay
