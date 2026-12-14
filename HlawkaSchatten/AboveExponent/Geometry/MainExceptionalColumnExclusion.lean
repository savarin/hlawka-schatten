/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import HlawkaSchatten.AboveExponent.Geometry.MainLowClosedExclusion
public import HlawkaSchatten.AboveExponent.Geometry.OneTHighExclusion

/-! # Excluding the exceptional positive column on the entire original finite interval -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry

/-- Both original low and high arguments exclude the same actual exceptional column. -/
theorem SharpTriple.no_one_t_through_seventeen_fourths {p : ℝ}
    (hp : criticalExponent < p) (hp4 : p ≤ 17/4) (Y : SharpTriple p) (k : Fin 3)
    (hw : ∀ m,0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn k k) (hD : ∀ m,m≠k → Y.IsDColumn m m)
    (hhead : stationarityTotal Y.inputs k < Y.pairUnit k k) : False := by
  by_cases hp3 : p ≤ 3
  · exact Y.no_one_t_low hp hp3 k hw hT hD hhead
  · exact Y.no_one_t_high hp (le_of_not_ge hp3) hp4 k hw hT hD

/-- All original actual signed column labels are negative once the exceptional case is excluded. -/
theorem SharpTriple.all_d_columns_through_seventeen_fourths {p : ℝ}
    (hp : criticalExponent < p) (hp4 : p ≤ 17/4) (Y : SharpTriple p)
    (hw : ∀ m,0 < stationarityTotal Y.inputs m)
    (hlabel : ∀ m,Y.HasColumnLabel m m)
    (hhead : ∀ m,Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m) :
    ∀ m,Y.IsDColumn m m := by
  have hu := Y.at_most_one_t_column hp hw hlabel
  intro m
  rcases hlabel m with hD | hT
  · exact hD
  · have hD (j : Fin 3) (hjm : j≠m) : Y.IsDColumn j j := by
      rcases hlabel j with hd | ht
      · exact hd
      · exact False.elim (hjm (hu j m ht hT))
    exact False.elim (Y.no_one_t_through_seventeen_fourths hp hp4 m hw hT hD (hhead m hT))

end HlawkaSchatten.AboveExponent
