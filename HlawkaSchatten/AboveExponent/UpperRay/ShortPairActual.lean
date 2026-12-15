module

public import HlawkaSchatten.AboveExponent.UpperRay.ShortInputCeiling
public import HlawkaSchatten.AboveExponent.UpperRay.ShortInputGeometry
public import HlawkaSchatten.AboveExponent.UpperRay.ShortPairHeadMass
public import HlawkaSchatten.AboveExponent.UpperRay.PairUniformBudget

/-! Actual original short-pair table: every physical member and pair retained together. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem short_pair_actual_table_geometry (j : Fin 4) {t p A ni d wi u0 u1 w0 w1 b v0 v1 : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : (17 / 4 : ℝ) ≤ p)
    (hA : (1361 / 1000 : ℝ) + (58 / 100 : ℝ) * (1 - (17 / 4 : ℝ) / p) ≤ A)
    (hni : ((7 / 5 - shortPairTableP j t) / (87 / 100) : ℝ) ≤ ni)
    (hd : 0 ≤ d) (hwi : 0 ≤ wi) (hgeometry : wi ≤ shortPairTableP j t - ni * d)
    (htheta : d ≤ (119 / 100 : ℝ) * wi)
    (hstationary : (1361 / 1000 : ℝ) * d ^ (p - 1) ≤
      (639 / 1000 : ℝ) * wi ^ (p - 1) + 2 * (11 / 25 : ℝ) ^ (p - 1))
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hrow0 : A * u0 ^ (p - 1) ≤ 1)
    (hrow1 : A * u1 ^ (p - 1) ≤ 1) (hmember : u0 ^ p + u1 ^ p + d ^ p = 1)
    (hw0 : w0 ∈ Icc (0 : ℝ) 1) (hw1 : w1 ∈ Icc (0 : ℝ) 1)
    (hmass : w0 ^ p + w1 ^ p ≤ 1)
    (hactual0 : shortPairTableP j t * v0 = w0 - ni * u0)
    (hactual1 : shortPairTableP j t * v1 = w1 - ni * u1)
    (hb : b ∈ Icc (0 : ℝ) 1)
    (hv0 : -(11 / 25 : ℝ) ≤ v0) (hv1 : -(11 / 25 : ℝ) ≤ v1)
    (hpair : b ^ p + |v0| ^ p + |v1| ^ p = 1) :
    d ^ p ≤ shortPairTableD j t ^ (17 / 4 : ℝ) ∧
      shortPairTableU j t ≤ u0 ∧ shortPairTableU j t ≤ u1 ∧
      v0 ≤ shortPairTableR j t * w0 ∧ v1 ≤ shortPairTableR j t * w1 ∧
      shortPairHeadFloor (shortPairTableR j t) ≤ b ∧
      |v0| ≤ shortPairTableR j t ∧ |v1| ≤ shortPairTableR j t := by
  have hdiag := short_pair_table_diagonal_power j ht hp hd hwi hni hgeometry htheta hstationary
  have hc0 := short_input_power_ceiling hp hA hu0 hrow0
  have hc1 := short_input_power_ceiling hp hA hu1 hrow1
  have hU0 := short_pair_table_input_lower j ht hp hu0 hmember hc1 hdiag
  have hmember1 : u1 ^ p + u0 ^ p + d ^ p = 1 := by linarith only [hmember]
  have hU1 := short_pair_table_input_lower j ht hp hu1 hmember1 hc0 hdiag
  have hsec0 := short_pair_table_actual_secant j ht hni hU0 hw0 hactual0
  have hsec1 := short_pair_table_actual_secant j ht hni hU1 hw1 hactual1
  have hrange := short_pair_table_ranges j ht
  have hR : shortPairTableR j t ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ) :=
    ⟨by linarith only [hrange.2.2.2.1], hrange.2.2.2.2⟩
  have hhead := short_pair_actual_head_floor hp hR hb hw0 hw1 hmass hv0 hv1 hsec0 hsec1 hpair
  have hR0 : 0 ≤ shortPairTableR j t := by linarith only [hR.1]
  have ha0 : |v0| ≤ shortPairTableR j t := by
    apply abs_le.mpr
    constructor
    · linarith only [hv0, hR.1]
    · exact hsec0.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw0.2 hR0)
  have ha1 : |v1| ≤ shortPairTableR j t := by
    apply abs_le.mpr
    constructor
    · linarith only [hv1, hR.1]
    · exact hsec1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw1.2 hR0)
  exact ⟨hdiag, hU0, hU1, hsec0, hsec1, hhead, ha0, ha1⟩

theorem short_pair_actual_table_budget (j : Fin 4) {t p b C r v0 v1 : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hp : (17 / 4 : ℝ) ≤ p)
    (hb : shortPairHeadFloor (shortPairTableR j t) ≤ b) (hb1 : b ≤ 1)
    (hC : 0 < C) (hC1 : C ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ (3 / 20 : ℝ))
    (hunit : C ^ p + 2 * (r * C) ^ p = 1)
    (hactual : b ^ p + |v0| ^ p + |v1| ^ p = 1)
    (hv0 : |v0| ≤ shortPairTableR j t) (hv1 : |v1| ≤ shortPairTableR j t) :
    let F := ((17 / 4 : ℝ) / p) * (147 / 200 : ℝ) ^ (p - 17 / 4)
    let Z := (v0 - r * b) ^ 2 + (v1 - r * b) ^ 2
    let L := 1 - (C ^ (p - 1) * b + (r * C) ^ (p - 1) * (v0 + v1))
    L ≤ F * shortPairBudget (shortPairTableR j t) * Z ∧
      shortPairBudget (shortPairTableR j t) < (196 / 1000 : ℝ) * shortPairTableP j t := by
  have hrange := short_pair_table_ranges j ht
  have hR : shortPairTableR j t ∈ Icc (11 / 25 : ℝ) (693 / 1000 : ℝ) :=
    ⟨by linarith only [hrange.2.2.2.1], hrange.2.2.2.2⟩
  have hhead := short_pair_head_floor_global hR
  have hquad := pair_actual_uniform_quadratic hp hhead.le hb hb1 hC hC1 hr hr1 hunit hactual hv0 hv1
    (by linarith only [hR.1]) hR.2
  exact ⟨hquad.1, short_pair_table_budget j ht⟩

end HlawkaSchatten.AboveExponent.UpperRay
