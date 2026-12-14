/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.AboveExponent.Checks.MainLowArgumentDomains
public import HlawkaSchatten.AboveExponent.Geometry.ActualTEndpointTransport
public import HlawkaSchatten.AboveExponent.Calculus.TProjectionEndpointBudgets

/-!
# Actual original LOW scalar arguments

Every required scalar argument comes from the SAME actual quartet.
All requested D and projected T domains are discharged internally.
-/

@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow

noncomputable def SharpTriple.mainDAngularArguments {p : ℝ} (Y : SharpTriple p)
    (i : Fin 3) : Fin 4 → ℝ :=
  ![Y.columnTotalRatio i i ^ (p - 1), Y.columnAbsRatio i i 0 ^ (p - 1),
    Y.columnAbsRatio i i 1 ^ (p - 1), Y.columnAbsRatio i i 2 ^ (p - 1)]

noncomputable def SharpTriple.mainTAngularArguments {p : ℝ} (Y : SharpTriple p)
    (rho : ℝ) (j : Fin 3) : ℝ := tEndpointPower rho (Y.tColumnThreeProjected 2 2 j)

def fourNatArguments (x : Fin 4 → ℝ) : ℕ → ℝ
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => x 3
  | _ => 0

def threeNatArguments (x : Fin 3 → ℝ) : ℕ → ℝ
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | _ => 0

noncomputable def SharpTriple.lowActualArguments {p : ℝ} (Y : SharpTriple p)
    (P : LowParameters) (b : Fin 2) : ℕ → ℕ → ℝ
  | 0 => fourNatArguments (Y.mainDAngularArguments 0)
  | 1 => fourNatArguments (Y.mainDAngularArguments 1)
  | 2 => threeNatArguments (Y.mainTAngularArguments (P.endpoints b : ℝ))
  | _ => fun _ => 0

/-- Every original projection endpoint has its exact closed real domain. -/
theorem Checks.MainLow.LowParameters.endpoint_real_mem (P : LowParameters) (b : Fin 2) :
    (P.endpoints b : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases b <;> cases h : P.kind <;> norm_num [LowParameters.endpoints, h]

/-- Every actual D argument has its prescribed original low interval. -/
theorem SharpTriple.main_d_argument_domains {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (i : Fin 3) (hw : 0 < stationarityTotal Y.inputs i)
    (hD : Y.IsDColumn i i) (j : Fin 4) :
    Y.mainDAngularArguments i j ∈ Set.Icc (0 : ℝ) (if j = 0 then 2 else 1) := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have htotal := Y.d_column_low_total_power hp hp3 i i hw hD
  have hinput (k : Fin 3) : Y.columnAbsRatio i i k ^ (p - 1) ∈ Set.Icc (0 : ℝ) 1 := by
    have hk := Y.d_column_input_ratio_domains hp i i hw hD k
    change Y.columnAbsRatio i i k ∈ Set.Ico (0 : ℝ) 1 at hk
    exact ⟨Real.rpow_nonneg hk.1 _, Real.rpow_le_one hk.1 hk.2.le hs.le⟩
  fin_cases j
  · change Y.columnTotalRatio i i ^ (p - 1) ∈ Set.Icc (0 : ℝ) 2
    exact ⟨htotal.1, htotal.2.le⟩
  · change Y.columnAbsRatio i i 0 ^ (p - 1) ∈ Set.Icc (0 : ℝ) 1
    exact hinput 0
  · change Y.columnAbsRatio i i 1 ^ (p - 1) ∈ Set.Icc (0 : ℝ) 1
    exact hinput 1
  · change Y.columnAbsRatio i i 2 ^ (p - 1) ∈ Set.Icc (0 : ℝ) 1
    exact hinput 2

/-- Every projected T argument has its original endpoint interval, without any projected row budget. -/
theorem SharpTriple.main_t_argument_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : 0 < stationarityTotal Y.inputs 2) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2) {rho : ℝ}
    (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (j : Fin 3) :
    Y.mainTAngularArguments rho j ∈ Set.Icc rho 1 := by
  have hd := Y.t_column_projected_domains hp 2 2 hT hw hhead
  have hG : Y.tColumnThreeProjected 2 2 j ∈ Set.Icc (0 : ℝ) 1 := by
    fin_cases j
    · change Y.tProjectedTotal 2 2 ∈ Set.Icc (0 : ℝ) 1
      exact hd.1
    · change Y.tProjectedInput 2 2 0 ∈ Set.Icc (0 : ℝ) 1
      exact hd.2 0
    · change Y.tProjectedInput 2 2 1 ∈ Set.Icc (0 : ℝ) 1
      exact hd.2 1
  exact tEndpointPower_mem hrho hG

/-- Every original low finite row pays the SAME actual angular arguments at either of its endpoints. -/
theorem SharpTriple.low_actual_knot_support {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    {P : LowParameters} {knot : ℕ} {R : Checks.Support.Row}
    (hbind : P.check knot R = true) (hcheck : R.check = true) (b : Fin 2) :
    (P.expectedSignature knot).value (lowChoose b) (Y.lowActualArguments P b) <
      ((P.expectedSignature knot).target : ℝ) := by
  have hd0 := Y.main_d_argument_domains hp hp3 0 (hw 0) hD0
  have hd1 := Y.main_d_argument_domains hp hp3 1 (hw 1) hD1
  have ht := Y.main_t_argument_domains hp (hw 2) hT hhead (P.endpoint_real_mem b)
  apply LowParameters.low_checked_support hbind hcheck b (Y.lowActualArguments P b)
  · intro j hj
    interval_cases j
    · simpa [SharpTriple.lowActualArguments, fourNatArguments] using hd0 (0 : Fin 4)
    · simpa [SharpTriple.lowActualArguments, fourNatArguments] using hd0 (1 : Fin 4)
    · simpa [SharpTriple.lowActualArguments, fourNatArguments] using hd0 (2 : Fin 4)
    · simpa [SharpTriple.lowActualArguments, fourNatArguments] using hd0 (3 : Fin 4)
  · intro j hj
    interval_cases j
    · simpa [SharpTriple.lowActualArguments, fourNatArguments] using hd1 (0 : Fin 4)
    · simpa [SharpTriple.lowActualArguments, fourNatArguments] using hd1 (1 : Fin 4)
    · simpa [SharpTriple.lowActualArguments, fourNatArguments] using hd1 (2 : Fin 4)
    · simpa [SharpTriple.lowActualArguments, fourNatArguments] using hd1 (3 : Fin 4)
  · intro j hj
    interval_cases j
    · simpa [SharpTriple.lowActualArguments, threeNatArguments] using ht (0 : Fin 3)
    · simpa [SharpTriple.lowActualArguments, threeNatArguments] using ht (1 : Fin 3)
    · simpa [SharpTriple.lowActualArguments, threeNatArguments] using ht (2 : Fin 3)

end HlawkaSchatten.AboveExponent
