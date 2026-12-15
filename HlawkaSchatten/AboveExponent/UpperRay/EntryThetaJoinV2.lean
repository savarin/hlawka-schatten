module

public import HlawkaSchatten.AboveExponent.UpperRay.EntryThetaRatioV3
public import HlawkaSchatten.AboveExponent.UpperRay.EntryThetaReserve
public import HlawkaSchatten.AboveExponent.UpperRay.EntryThetaMass
public import HlawkaSchatten.AboveExponent.UpperRay.EntryThetaTerminal

/-! Original theta bootstrap: full terminal comparison and exact scalar assembly. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.UpperRay
open Set

theorem entry_theta_terminal_impossible {s ell z w d : ℝ}
    (hs : (13 / 4 : ℝ) ≤ s) (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hz : z ∈ Icc (57 / 100 : ℝ) (69 / 100 : ℝ)) (hw : 0 ≤ w)
    (hwcap : w ≤ 1 - (18 / 25 : ℝ) * z)
    (hd : min ((257 / 250 : ℝ) * z + 609 / 5000)
      ((24 / 25 : ℝ) * z + 4031 / 25000) ≤ d)
    (hstationary : (2 - ell) * d ^ s ≤ ell * w ^ s + 2 * z ^ s) : False := by
  let D := min ((257 / 250 : ℝ) * z + 609 / 5000)
    ((24 / 25 : ℝ) * z + 4031 / 25000)
  have hz0 : 0 ≤ z := by linarith only [hz.1]
  have hzD : z ≤ D := by
    apply le_min <;> linarith only [hz.1, hz.2]
  have hWD : 1 - (18 / 25 : ℝ) * z ≤ D := by
    apply le_min <;> linarith only [hz.1]
  have hD : 0 < D := by linarith only [hzD, hz.1]
  have hW : 0 ≤ 1 - (18 / 25 : ℝ) * z := hw.trans hwcap
  have hDelta : 0 ≤ s - (13 / 4 : ℝ) := by linarith only [hs]
  have hsexp : s = (13 / 4 : ℝ) + (s - 13 / 4) := by ring
  have hw0 := Real.rpow_le_rpow hw hwcap (by norm_num : (0 : ℝ) ≤ 13 / 4)
  have hw1 := Real.rpow_le_rpow hw (hwcap.trans hWD) hDelta
  have hz1 := Real.rpow_le_rpow hz0 hzD hDelta
  have hwbound : w ^ s ≤ (1 - (18 / 25 : ℝ) * z) ^ (13 / 4 : ℝ) * D ^ (s - 13 / 4) := by
    conv_lhs => rw [hsexp, Real.rpow_add_of_nonneg hw (by norm_num) hDelta]
    exact mul_le_mul hw0 hw1 (Real.rpow_nonneg hw _) (Real.rpow_nonneg hW _)
  have hzbound : z ^ s ≤ z ^ (13 / 4 : ℝ) * D ^ (s - 13 / 4) := by
    conv_lhs => rw [hsexp, Real.rpow_add_of_nonneg hz0 (by norm_num) hDelta]
    exact mul_le_mul_of_nonneg_left hz1 (Real.rpow_nonneg hz0 _)
  have hbase := entry_theta_terminal_fixed hz
  change (639 / 1000 : ℝ) * (1 - (18 / 25 : ℝ) * z) ^ (13 / 4 : ℝ) +
    2 * z ^ (13 / 4 : ℝ) < (1361 / 1000 : ℝ) * D ^ (13 / 4 : ℝ) at hbase
  have hstrict := mul_lt_mul_of_pos_right hbase (Real.rpow_pos_of_pos hD (s - 13 / 4))
  have heD : D ^ (13 / 4 : ℝ) * D ^ (s - 13 / 4) = D ^ s := by
    rw [← Real.rpow_add hD]
    congr 1
    ring
  have hfinal : (639 / 1000 : ℝ) * w ^ s + 2 * z ^ s < (1361 / 1000 : ℝ) * D ^ s := by
    rw [← heD]
    nlinarith only [hstrict, hwbound, hzbound]
  have hDpow := Real.rpow_le_rpow hD.le hd (show 0 ≤ s by linarith only [hs])
  have hDL := mul_le_mul_of_nonneg_left hDpow (by norm_num : (0 : ℝ) ≤ 1361 / 1000)
  have hAd := mul_le_mul_of_nonneg_right
    (show (1361 / 1000 : ℝ) ≤ 2 - ell by linarith only [hell])
    (Real.rpow_nonneg (hD.le.trans hd) s)
  have hLam := mul_le_mul_of_nonneg_right hell (Real.rpow_nonneg hw s)
  nlinarith only [hDL, hAd, hLam, hfinal, hstationary]

theorem entry_theta_counterfactual_exclusion {s ell x k P d w z u c : ℝ}
    (hs : (13 / 4 : ℝ) ≤ s) (hell0 : 0 ≤ ell) (hell : ell ≤ (639 / 1000 : ℝ))
    (hx : x ∈ Ioc (0 : ℝ) 1) (hk : (21 / 100 : ℝ) ≤ k)
    (hPfloor : (57 / 100 : ℝ) ≤ P) (hP0 : (24 / 25 : ℝ) * x ≤ P)
    (hP1 : x + (119 / 500 : ℝ) - k ≤ P)
    (hz : z ∈ Icc (0 : ℝ) (69 / 100 : ℝ)) (hw : 0 ≤ w)
    (hWP : w + z * P ≤ 1) (htheta : (119 / 100 : ℝ) * w ≤ d)
    (hstationary : (2 - ell) * d ^ s ≤ ell * w ^ s + 2 * z ^ s)
    (hu : 0 ≤ u) (hc : (133 / 200 : ℝ) ≤ c)
    (hrow : (2 - ell) * u ^ s + ell * w ^ s + z ^ s = c)
    (hbalance : z * P + u * k ≤ x * d) : False := by
  have hd0 : 0 ≤ d := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 119 / 100) hw).trans htheta
  have hratio := entry_theta_counterfactual_ratio hs hell0 hell hd0 hw hz.1 htheta hstationary
  have hsmall : w ≤ (21 / 20 : ℝ) * z := by nlinarith only [htheta, hratio, hz.1]
  have hPf := mul_le_mul_of_nonneg_left hPfloor hz.1
  have hlarge : w ≤ 1 - (57 / 100 : ℝ) * z := by nlinarith only [hWP, hPf]
  have hU := entry_theta_remaining_input hs hell0 hell hz hw hsmall hlarge hu hc hrow
  have hk0 : 0 ≤ k := by linarith only [hk]
  have hUk := mul_le_mul_of_nonneg_right hU.le hk0
  have hbal : z * P + (29 / 50 : ℝ) * k ≤ x * d := by linarith only [hbalance, hUk]
  have hmin := entry_theta_mass_min hx.1 hz.1 hk hP0 hP1 hbal
  by_cases hxsmall : x ≤ (3 / 4 : ℝ)
  · have hbad := entry_theta_mass_small_x hx.1 hxsmall hz
    linarith only [hbad, hmin, hratio]
  · by_cases hzsmall : z ≤ (57 / 100 : ℝ)
    · have hbad := entry_theta_mass_small_z hx.1 hx.2 ⟨hz.1, hzsmall⟩
      linarith only [hbad, hmin, hratio]
    · have hD := entry_theta_mass_terminal hx.1 hx.2 hz.1 hk hP0 hP1 hbal
      have hPx : (18 / 25 : ℝ) ≤ P := by linarith only [hxsmall, hP0]
      have hPz := mul_le_mul_of_nonneg_left hPx hz.1
      have hW : w ≤ 1 - (18 / 25 : ℝ) * z := by nlinarith only [hWP, hPz]
      exact entry_theta_terminal_impossible hs hell0 hell
        ⟨by linarith only [hzsmall], hz.2⟩ hw hW hD hstationary

end HlawkaSchatten.AboveExponent.UpperRay
