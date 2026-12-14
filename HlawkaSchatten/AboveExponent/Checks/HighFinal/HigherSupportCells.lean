/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.HighFinal.HigherNodeCoverage

/-!
# Actual endpoint reserves for the original support cells

All metadata and original integer fences are discharged by their
already-checked theorems. There is no finite-check premise here.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.HighFinal

/-- Every original row has all of its original interpolation and discriminant guards. -/
theorem support_parameter_domain (row : Fin 6) : parameterDomain (parameterAt row) := by
  have hall := all_support_metadata
  unfold supportMetadataCheck at hall
  have hr := (List.all_eq_true.mp hall) row (by simp)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hr).1

/-- Each actual cell's endpoint witnesses retain at least the whole incident interval width. -/
theorem support_cell_metadata (row : Fin 6) (side : Bool) (ab : ℚ × ℚ)
    (hab : ab ∈ supportCells side) :
    (0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1) ∧
      nodePresent row side ab.1 (ab.2 - ab.1) = true ∧
      nodePresent row side ab.2 (ab.2 - ab.1) = true := by
  have hall := all_support_metadata
  unfold supportMetadataCheck at hall
  have hr := (List.all_eq_true.mp hall) row (by simp)
  have hs := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hr).2) side (by cases side <;> simp)
  have hc := (List.all_eq_true.mp hs) ab hab
  rcases Bool.and_eq_true_iff.mp hc with ⟨hc0, hhi⟩
  rcases Bool.and_eq_true_iff.mp hc0 with ⟨hg, hlo⟩
  exact ⟨of_decide_eq_true hg, hlo, hhi⟩

/-- The original quadratic coefficient is nonnegative at both checked i endpoints. -/
theorem support_quadratic_coefficient_nonneg (row : Fin 6) (side : Bool) :
    0 ≤ (1 - supportSideI row side / ((parameterAt row).h * (parameterAt row).U)) *
      ((parameterAt row).k - supportSideI row side) := by
  let P := parameterAt row
  let i := supportSideI row side
  let Q := P.h * P.U
  have hP := support_parameter_domain row
  have hk : 0 < P.k := hP.2.2.1.trans hP.2.2.2.1
  have hQ : 0 < Q := hk.trans hP.2.2.2.2.2.2.1
  have hi : 0 ≤ i ∧ i ≤ P.k := by
    cases side
    · exact ⟨le_rfl, hk.le⟩
    · exact ⟨hP.2.2.1.le, hP.2.2.2.1.le⟩
  have hiQ : i ≤ Q := hi.2.trans hP.2.2.2.2.2.2.1.le
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one hQ).mpr hiQ)) (sub_nonneg.mpr hi.2)

/-- A present original node supplies the exact quadratic reserve for the requested incident width. -/
theorem support_node_quadratic_reserve (row : Fin 6) (side : Bool) (x width : ℚ)
    (hw : 0 ≤ width) (hnode : nodePresent row side x width = true) :
    let P := parameterAt row
    let i := supportSideI row side
    let Q := P.h * P.U
    let A := (1 - i / Q) * (P.k - i)
    let B := (1 - i / Q) * (P.L - P.k + i)
    let C := 1 - P.L + P.D + i / Q
    HlawkaSchatten.AboveExponent.positiveColumnSupport (P.U : ℝ) (x : ℝ)
      (((P.k - i) * (1 - x) : ℚ) : ℝ) ≤ ((A * x ^ 2 + B * x + C - A * width ^ 2 / 4 : ℚ) : ℝ) := by
  let P := parameterAt row
  let i := supportSideI row side
  let Q := P.h * P.U
  let A := (1 - i / Q) * (P.k - i)
  let B := (1 - i / Q) * (P.L - P.k + i)
  let C := 1 - P.L + P.D + i / Q
  unfold nodePresent at hnode
  rcases List.any_eq_true.mp hnode with ⟨entry, hem, hfields⟩
  have hm : entry.row = row.val ∧ entry.i = i ∧ entry.x = x ∧ width ≤ entry.width :=
    of_decide_eq_true hfields
  rcases all_higher_nodes_real entry hem with ⟨P', hget, hbound⟩
  have hgetP : parameters[entry.row]? = some P := by
    rw [hm.1]
    exact List.getElem?_eq_getElem row.isLt
  have heqP : P' = P := Option.some.inj (hget.symm.trans hgetP)
  rw [heqP] at hbound
  have hright : higherNodeRight P entry = A * x ^ 2 + B * x + C - A * entry.width ^ 2 / 4 := by
    unfold higherNodeRight
    rw [hm.2.1, hm.2.2.1]
    dsimp only [A, B, C, Q]
    ring
  rw [hright, hm.2.1, hm.2.2.1] at hbound
  have hA : 0 ≤ A := support_quadratic_coefficient_nonneg row side
  have hentry : 0 ≤ entry.width := hw.trans hm.2.2.2
  have hsq : width ^ 2 ≤ entry.width ^ 2 := (sq_le_sq₀ hw hentry).mpr hm.2.2.2
  have hscaled := mul_le_mul_of_nonneg_left hsq hA
  have hweak : A * x ^ 2 + B * x + C - A * entry.width ^ 2 / 4 ≤
      A * x ^ 2 + B * x + C - A * width ^ 2 / 4 := by linarith only [hscaled]
  exact hbound.trans (by exact_mod_cast hweak)

end HlawkaSchatten.AboveExponent.Checks.HighFinal
