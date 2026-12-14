/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
public import HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001
public import HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002
public import HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
public import HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004
public import HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005
/-! Complete original6peak cells with every200paid signature and scalar proof. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.MainPeak
open HlawkaSchatten.AboveExponent.Checks.Support

structure PeakCellPayload where
  vertexCount : ℕ
  parameters : Fin vertexCount → PeakParameters
  rows : Fin vertexCount → Fin 5 → Row
  xyz : Fin 3 → ℚ
  bindings : ∀ v k,(parameters v).check k (rows v k)=true
  rowChecks : ∀ v k,(rows v k).check=true
  sameXYZ : ∀ v,(parameters v).xyz=xyz

def peakCellPayload000 : PeakCellPayload where
  vertexCount := 6
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params5]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow676.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow677.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow678.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow679.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow680.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow681.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow682.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow683.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow684.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow685.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow686.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow687.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow688.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow689.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow690.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow691.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow692.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow693.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow694.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow695.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow696.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow697.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow698.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow699.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow700.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow701.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow702.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow703.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow704.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow705.row]]
  xyz := HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.xyz
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked676
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked677
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked678
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked679
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked680
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked681
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked682
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked683
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked684
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked685
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked686
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked687
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked688
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked689
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked690
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked691
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked692
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked693
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked694
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked695
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked696
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked697
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked698
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked699
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked700
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked701
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked702
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked703
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked704
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked705
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow676.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow677.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow678.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow679.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow680.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow681.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow682.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow683.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow684.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow685.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow686.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow687.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow688.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow689.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow690.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow691.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow692.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow693.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow694.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow695.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow696.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow697.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow698.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow699.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow700.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow701.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow702.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow703.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow704.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow705.checked
  sameXYZ := by
    intro v
    fin_cases v <;> rfl
def peakCellPayload001 : PeakCellPayload where
  vertexCount := 6
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.params5]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow706.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow707.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow708.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow709.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow710.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow711.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow712.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow713.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow714.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow715.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow716.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow717.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow718.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow719.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow720.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow721.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow722.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow723.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow724.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow725.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow726.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow727.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow728.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow729.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow730.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow731.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow732.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow733.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow734.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow735.row]]
  xyz := HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.xyz
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked706
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked707
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked708
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked709
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked710
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked711
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked712
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked713
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked714
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked715
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked716
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked717
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked718
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked719
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked720
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked721
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked722
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked723
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked724
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked725
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked726
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked727
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked728
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked729
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked730
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked731
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked732
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked733
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked734
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell001.checked735
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow706.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow707.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow708.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow709.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow710.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow711.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow712.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow713.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow714.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow715.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow716.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow717.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow718.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow719.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow720.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow721.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow722.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow723.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow724.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow725.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow726.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow727.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow728.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow729.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow730.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow731.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow732.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow733.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow734.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow735.checked
  sameXYZ := by
    intro v
    fin_cases v <;> rfl
def peakCellPayload002 : PeakCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params5, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params6, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow736.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow737.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow738.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow739.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow740.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow741.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow742.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow743.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow744.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow745.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow746.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow747.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow748.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow749.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow750.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow751.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow752.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow753.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow754.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow755.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow756.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow757.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow758.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow759.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow760.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow761.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow762.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow763.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow764.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow765.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow766.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow767.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow768.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow769.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow770.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow771.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow772.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow773.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow774.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow775.row]]
  xyz := HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.xyz
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked736
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked737
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked738
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked739
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked740
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked741
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked742
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked743
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked744
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked745
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked746
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked747
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked748
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked749
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked750
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked751
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked752
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked753
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked754
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked755
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked756
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked757
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked758
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked759
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked760
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked761
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked762
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked763
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked764
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked765
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked766
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked767
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked768
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked769
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked770
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked771
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked772
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked773
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked774
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell002.checked775
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow736.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow737.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow738.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow739.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow740.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow741.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow742.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow743.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow744.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow745.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow746.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow747.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow748.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow749.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow750.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow751.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow752.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow753.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow754.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow755.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow756.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow757.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow758.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow759.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow760.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow761.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow762.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow763.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow764.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow765.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow766.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow767.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow768.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow769.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow770.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow771.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow772.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow773.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow774.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow775.checked
  sameXYZ := by
    intro v
    fin_cases v <;> rfl
def peakCellPayload003 : PeakCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params5, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params6, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow776.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow777.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow778.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow779.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow780.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow781.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow782.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow783.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow784.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow785.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow786.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow787.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow788.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow789.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow790.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow791.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow792.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow793.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow794.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow795.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow796.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow797.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow798.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow799.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow800.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow801.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow802.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow803.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow804.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow805.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow806.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow807.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow808.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow809.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow810.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow811.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow812.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow813.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow814.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow815.row]]
  xyz := HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.xyz
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked776
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked777
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked778
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked779
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked780
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked781
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked782
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked783
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked784
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked785
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked786
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked787
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked788
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked789
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked790
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked791
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked792
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked793
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked794
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked795
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked796
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked797
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked798
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked799
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked800
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked801
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked802
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked803
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked804
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked805
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked806
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked807
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked808
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked809
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked810
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked811
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked812
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked813
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked814
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked815
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow776.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow777.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow778.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow779.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow780.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow781.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow782.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow783.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow784.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow785.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow786.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow787.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow788.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow789.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow790.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow791.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow792.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow793.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow794.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow795.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow796.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow797.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow798.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow799.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow800.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow801.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow802.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow803.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow804.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow805.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow806.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow807.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow808.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow809.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow810.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow811.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow812.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow813.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow814.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow815.checked
  sameXYZ := by
    intro v
    fin_cases v <;> rfl
def peakCellPayload004 : PeakCellPayload where
  vertexCount := 6
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.params5]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow816.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow817.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow818.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow819.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow820.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow821.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow822.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow823.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow824.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow825.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow826.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow827.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow828.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow829.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow830.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow831.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow832.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow833.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow834.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow835.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow836.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow837.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow838.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow839.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow840.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow841.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow842.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow843.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow844.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow845.row]]
  xyz := HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.xyz
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked816
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked817
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked818
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked819
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked820
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked821
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked822
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked823
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked824
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked825
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked826
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked827
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked828
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked829
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked830
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked831
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked832
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked833
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked834
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked835
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked836
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked837
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked838
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked839
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked840
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked841
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked842
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked843
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked844
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell004.checked845
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow816.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow817.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow818.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow819.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow820.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow821.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow822.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow823.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow824.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow825.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow826.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow827.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow828.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow829.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow830.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow831.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow832.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow833.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow834.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow835.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow836.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow837.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow838.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow839.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow840.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow841.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow842.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow843.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow844.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow845.checked
  sameXYZ := by
    intro v
    fin_cases v <;> rfl
def peakCellPayload005 : PeakCellPayload where
  vertexCount := 6
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.params0, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.params1, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.params2, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.params3, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.params4, HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.params5]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow846.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow847.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow848.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow849.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow850.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow851.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow852.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow853.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow854.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow855.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow856.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow857.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow858.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow859.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow860.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow861.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow862.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow863.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow864.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow865.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow866.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow867.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow868.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow869.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow870.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow871.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow872.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow873.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow874.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow875.row]]
  xyz := HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.xyz
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked846
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked847
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked848
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked849
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked850
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked851
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked852
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked853
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked854
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked855
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked856
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked857
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked858
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked859
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked860
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked861
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked862
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked863
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked864
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked865
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked866
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked867
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked868
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked869
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked870
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked871
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked872
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked873
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked874
    · exact HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell005.checked875
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow846.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow847.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow848.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow849.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow850.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow851.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow852.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow853.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow854.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow855.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow856.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow857.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow858.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow859.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow860.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow861.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow862.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow863.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow864.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow865.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow866.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow867.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow868.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow869.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow870.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow871.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow872.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow873.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow874.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow875.checked
  sameXYZ := by
    intro v
    fin_cases v <;> rfl
def peakCellPayloads : Fin 6 → PeakCellPayload :=
  ![peakCellPayload000, peakCellPayload001, peakCellPayload002, peakCellPayload003, peakCellPayload004, peakCellPayload005]
end HlawkaSchatten.AboveExponent.Checks.MainPeak
