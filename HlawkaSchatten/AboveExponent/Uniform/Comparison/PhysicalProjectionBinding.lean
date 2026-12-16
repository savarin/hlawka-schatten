/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HlawkaSchatten.AboveExponent.Uniform.Comparison.PhysicalPayment
public import HlawkaSchatten.AboveExponent.Uniform.Trial.SignedReference

/-! Raw physical payments use the exact signed projection errors of the shared energy inequality. -/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Uniform
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

theorem scalarSignedInputUnit_projectionStar (p r : ℝ) (i : Fin 3) :
    scalarSignedInputUnit p r i = projectionStar (scalarReferenceU p r)
      (scalarTrialParameter r * scalarReferenceU p r) i := by
  ext j
  rw [scalarSignedInputUnit_coordinate]
  rfl

theorem scalarInputPrices_sum (u md mo : ℝ) (i : Fin 3) (e : Fin 3 → ℝ) :
    (∑ j, scalarInputPrices u md mo i j * e j ^ 2) =
      (md / u) * e i ^ 2 + (mo / u) * (e (projectionNext i) ^ 2 + e (projectionPrev i) ^ 2) := by
  fin_cases i <;> simp [scalarInputPrices, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring

theorem smul_div_vector {n : ℝ} (hn : 0 < n) (X : Fin 3 → ℝ) :
    n • (fun j => X j / n) = X := by
  ext j
  change n * (X j / n) = X j
  field_simp [hn.ne']

theorem input_payment_to_projection {p r A theta md mo : ℝ}
    (hr0 : 0 ≤ r) (hr15 : r ≤ 3 / 20)
    (rows : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) (i : Fin 3) (hn : 0 < n i)
    (hpaid : uniformPhysicalPayment p A theta (scalarInputLength p r) (n i)
      (scalarInputPrices (scalarReferenceU p r) md mo i)
      (fun j => rows i j / n i) (scalarSignedInputUnit p r i)) :
    ∃ f : ℝ,
      let e := fun j => projectionInputError rows n (scalarReferenceU p r)
        (scalarTrialParameter r * scalarReferenceU p r) i j -
        f * projectionStar (scalarReferenceU p r) (scalarTrialParameter r * scalarReferenceU p r) i j
      (md / scalarReferenceU p r) * e i ^ 2 + (mo / scalarReferenceU p r) *
        (e (projectionNext i) ^ 2 + e (projectionPrev i) ^ 2) ≤
        A * (normSupportDefect p (rows i) (cyclicReference p (scalarTrialParameter r) i) -
          theta * normSupportDefect p (cyclicReference p (scalarTrialParameter r) i) (rows i)) := by
  obtain ⟨f, hf⟩ := hpaid
  rw [smul_div_vector hn, scalarSignedReference_rows hr0 hr15 i] at hf
  refine ⟨f, ?_⟩
  dsimp only
  let e := fun j => projectionInputError rows n (scalarReferenceU p r)
    (scalarTrialParameter r * scalarReferenceU p r) i j -
    f * projectionStar (scalarReferenceU p r) (scalarTrialParameter r * scalarReferenceU p r) i j
  have he (j : Fin 3) : e j =
      n i * (rows i j / n i - scalarSignedInputUnit p r i j) - f * scalarSignedInputUnit p r i j := by
    dsimp only [e, projectionInputError]
    rw [scalarSignedInputUnit_projectionStar]
    field_simp [hn.ne']
    <;> ring
  change (md / scalarReferenceU p r) * e i ^ 2 + (mo / scalarReferenceU p r) *
    (e (projectionNext i) ^ 2 + e (projectionPrev i) ^ 2) ≤ _
  rw [← scalarInputPrices_sum (scalarReferenceU p r) md mo i e]
  simp_rw [he]
  exact hf

theorem total_payment_to_projection {p r mu theta mw : ℝ}
    (rows : Fin 3 → Fin 3 → ℝ)
    (hpaid : uniformPhysicalPayment p mu theta 1 1
      (fun _j => mw / scalarReferenceU p r) (projectionTotal rows) (scalarTotalUnit p)) :
    ∃ gamma : ℝ, (mw / scalarReferenceU p r) *
      (∑ j, (projectionTotalError rows (scalarReferenceA p) j - gamma) ^ 2) ≤
      mu * (normSupportDefect p (projectionTotal rows) (scalarTotalUnit p) -
        theta * normSupportDefect p (scalarTotalUnit p) (projectionTotal rows)) := by
  obtain ⟨f, hf⟩ := hpaid
  simp only [one_mul, one_smul] at hf
  rw [← Finset.mul_sum] at hf
  refine ⟨f * scalarReferenceA p, ?_⟩
  simpa only [projectionTotalError, scalarTotalUnit] using hf

end HlawkaSchatten.AboveExponent.Uniform
