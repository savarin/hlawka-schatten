/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Geometry.MainFloorActualRows
public import HlawkaSchatten.AboveExponent.Checks.MainFloorKnotBounds
/-! # All original actual floor domains at BOTH selected closed knots -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainFloor

noncomputable def SharpTriple.floorNatPowerRows {p : ℝ} (Y : SharpTriple p) (i j : ℕ) : ℝ :=
  if hi : i<3 then if hj : j<4 then Y.floorPowerRows ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem SharpTriple.floor_nat_power_rows_fin {p : ℝ} (Y : SharpTriple p) (i : Fin 3) (j : Fin 4) :
    Y.floorNatPowerRows i.val j.val=Y.floorPowerRows i j := by
  simp [SharpTriple.floorNatPowerRows,i.isLt,j.isLt]

/-- Both endpoint domains follow from actual strict charges; there is no new angular guard. -/
theorem SharpTriple.floor_rows_both_endpoint_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (k : Fin 4) (hell : sharpReciprocal p ≤ (curveKnotL k.castSucc:ℝ))
    (i : Fin 3) (j : Fin 4) :
    0 ≤ Y.floorPowerRows i j ∧
      Y.floorPowerRows i j ≤ (if j=0 then 2 else (mainInputCap (curveNext k):ℝ)) ∧
      Y.floorPowerRows i j ≤ (if j=0 then 2 else (mainInputCap k.castSucc:ℝ)) := by
  have hnonneg := Y.floor_rows_nonneg hp hw hD i j
  have hinput (q : Fin 3) : Y.floorPowerRows i q.succ ≤ (mainInputCap (curveNext k):ℝ) ∧
      Y.floorPowerRows i q.succ ≤ (mainInputCap k.castSucc:ℝ) := by
    have hc := (Y.d_column_charged_ratios_lt_one hp i i (hw i) (hD i)).2 q
    have he : Y.floorPowerRows i q.succ=Y.columnAbsRatio i i q^(p-1) := by fin_cases q <;> rfl
    dsimp only [SharpTriple.columnAbsRatio] at he
    rw [← he] at hc
    exact main_floor_actual_input_domain k (Y.floor_rows_nonneg hp hw hD i q.succ)
      (Y.floor_rows_input_le_one hp hw hD i q) hell hc.le
  refine ⟨hnonneg,?_⟩
  fin_cases j
  · have h := Y.ddd_total_entry_le_two hp hw hD i
    simpa [SharpTriple.floorPowerRows] using And.intro h h
  · simpa using hinput 0
  · simpa using hinput 1
  · simpa using hinput 2

/-- Every finite requested entry of the literal natural-index interface is paid on both endpoints. -/
theorem SharpTriple.floor_nat_both_endpoint_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (k : Fin 4) (hell : sharpReciprocal p ≤ (curveKnotL k.castSucc:ℝ)) :
    (∀ i,i<3 → ∀ j,j<4 → 0 ≤ Y.floorNatPowerRows i j ∧
      Y.floorNatPowerRows i j ≤ (if j=0 then 2 else (mainInputCap (curveNext k):ℝ))) ∧
    (∀ i,i<3 → ∀ j,j<4 → 0 ≤ Y.floorNatPowerRows i j ∧
      Y.floorNatPowerRows i j ≤ (if j=0 then 2 else (mainInputCap k.castSucc:ℝ))) := by
  constructor
  · intro i hi j hj
    have h := Y.floor_rows_both_endpoint_domains hp hw hD k hell ⟨i,hi⟩ ⟨j,hj⟩
    have he : Y.floorNatPowerRows i j=Y.floorPowerRows ⟨i,hi⟩ ⟨j,hj⟩ := by
      simp only [SharpTriple.floorNatPowerRows,dif_pos hi,dif_pos hj]
    rw [he]
    exact ⟨h.1,by simpa using h.2.1⟩
  · intro i hi j hj
    have h := Y.floor_rows_both_endpoint_domains hp hw hD k hell ⟨i,hi⟩ ⟨j,hj⟩
    have he : Y.floorNatPowerRows i j=Y.floorPowerRows ⟨i,hi⟩ ⟨j,hj⟩ := by
      simp only [SharpTriple.floorNatPowerRows,dif_pos hi,dif_pos hj]
    rw [he]
    exact ⟨h.1,by simpa using h.2.2⟩

end HlawkaSchatten.AboveExponent
