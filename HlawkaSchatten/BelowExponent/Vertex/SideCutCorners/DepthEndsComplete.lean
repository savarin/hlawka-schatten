/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.Vertex.SideCutCorners.Assembly
public import HlawkaSchatten.BelowExponent.Vertex.SideCutCorners.PointsComplete
public import HlawkaSchatten.BelowExponent.Vertex.SideConeDepthEnds
public import HlawkaSchatten.BelowExponent.Vertex.SideDepthInterpolation

/-!
# The vertex side from its two end depths

The outer rows keep their full proof: the checked corner points and curvature cells give the
weight signs and the outer row tests at every depth in `[0, 1/6]`, so in particular at `0` and
`1/6`. The near-cone rows use only the two end layers of near-cone cells
(`scDepthEndsGrid`). `rowAt_of_depth_ends` interpolates the two endpoint witnesses in depth.
Same statement as `rowAt_vertexSide_optimized`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false

@[expose] public section

namespace HlawkaSchatten.BelowExponent.Vertex

private theorem scDirectionSlab_cover' {A B E : RatBounds} {depths : List RatBounds} {n : ℕ}
    {a b η : ℝ} (ha : A.Contains a) (hb : B.Contains b) (he : E.Contains η)
    (hn : 0 < n) (hmem : E ∈ depths) :
    ∃ c ∈ scDirectionSlab A B n depths, c.Contains a b η := by
  obtain ⟨k, hk⟩ := RatBounds.subinterval_cover hb hn
  refine ⟨⟨A, B.subinterval n k.val,E⟩, ?_, ha, hk, he⟩
  exact List.mem_flatMap.mpr ⟨k, by simp, List.mem_map.mpr ⟨E, hmem, rfl⟩⟩

private theorem scParameterFamily_cover' {a b η : ℝ} {E : RatBounds} {D : List RatBounds}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1/40) (hb : b ≤ 1/2) (hab : 1/5 ≤ a+b)
    (he : E.Contains η) (hE : E ∈ D) : ∃ c ∈ scParameterFamily D, c.Contains a b η := by
  by_cases hmid : a ≤ 1/80
  · have hA : (⟨0,1/80⟩ : RatBounds).Contains a := by
      norm_num [RatBounds.Contains]
      exact ⟨ha,hmid⟩
    have hB : (⟨3/16,1/2⟩ : RatBounds).Contains b := by
      norm_num [RatBounds.Contains]
      exact ⟨by linarith only [hmid, hab], hb⟩
    obtain ⟨c, hc, hp⟩ := scDirectionSlab_cover' hA hB he (by decide : 0 < 25) hE
    exact ⟨c, List.mem_append_left _ hc, hp⟩
  · have hA : (⟨1/80,1/40⟩ : RatBounds).Contains a := by
      norm_num [RatBounds.Contains]
      exact ⟨(le_of_not_ge hmid),ha₁⟩
    have hB : (⟨7/40,1/2⟩ : RatBounds).Contains b := by
      norm_num [RatBounds.Contains]
      exact ⟨by linarith only [ha₁, hab], hb⟩
    obtain ⟨c, hc, hp⟩ := scDirectionSlab_cover' hA hB he (by decide : 0 < 26) hE
    exact ⟨c, List.mem_append_right _ hc, hp⟩

/-- The near-cone row test at the two end depths, from the two end layers of cells. -/
theorem scDepthEnds_nearGap {a b h : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1/40) (hb : b ≤ 1-a-b)
    (hab : 1/5 ≤ a+b) (hh : h = 0 ∨ h = 1/6) {z : Row} (hz : InSideNearCone z) :
    0 ≤ parameterGap criticalQ z a b h := by
  have hb₁ : b ≤ 1/2 := by linarith only [ha, hb]
  obtain ⟨E, hE, he⟩ : ∃ E ∈ scDepthEnds, E.Contains h := by
    rcases hh with rfl | rfl
    · exact ⟨⟨0, 1/40⟩, by simp [scDepthEnds], by norm_num [RatBounds.Contains]⟩
    · exact ⟨⟨13/80, 1/6⟩, by simp [scDepthEnds], by norm_num [RatBounds.Contains]⟩
  obtain ⟨c, hc, hp⟩ := scParameterFamily_cover' ha ha₁ hb₁ hab he hE
  obtain ⟨hnz, hu₀, hu₁, hv₀, hv₁, hcut⟩ := hz
  have hq : 1 < criticalQ := by linarith only [criticalQ_bracket.1]
  exact parameterGap_of_near_ratios hq hnz
    (sideConeOn_of_rowGrid (scDepthEnds_rows c hc) hp hu₀ hu₁ hv₀ hv₁ hcut)

set_option maxRecDepth 30000 in
/-- The checked outer corner points, as in `rowAt_vertexSide_of_cut_corners`. -/
theorem scCutOuter_corners : ∀ cert ∈ scCutCurvatureCertificates, ∀ z,
    ¬ InSideNearCone z → CellCornerMargins cert.cell cert.margins z := by
  apply sideCornerGridLookup_sound (applies := fun z => ¬ InSideNearCone z) scCutOuterLinks_checked
  intro n p hp
  have hm : p ∈ scCutOuterPointBlocks.flatMap Array.toList := sideCornerBlockLookup_mem hp
  rw [scCutOuterPoints_toList] at hm
  exact sideCornerEntriesOK_mem scCutOuterPoints_checked hm

set_option maxRecDepth 30000 in
/-- The vertex side from the near-cone cells at the two end depths and the full outer proof. -/
theorem rowAt_vertexSide_depth_ends {t : Profile} (ht : OrderedInterior t)
    (hmin : minDirection t ≤ 1 / 40) (hmax : maxDirection t ≤ 4 / 5)
    (hdepth : vertexDepth t ≤ 1 / 8) : RowAt criticalQ t := by
  classical
  have hq : 1 < criticalQ := by linarith only [criticalQ_bracket.1]
  have hq₁ : criticalQ ≤ 8/5 := by linarith only [criticalQ_bracket.2]
  apply rowAt_of_depth_ends hq hq₁ ht hmin hmax hdepth
  intro a b h ha ha₁ hb hab hh
  have hη : 0 ≤ h := by rcases hh with rfl | rfl <;> norm_num
  have hη₁ : h ≤ 1/6 := by rcases hh with rfl | rfl <;> norm_num
  obtain ⟨hweight, houter⟩ := side_curvature_rows_of_grid scCutCurvatureCertificates_cells
    scCutOuter_corners ha ha₁ hb hab hη hη₁
  refine ⟨hweight, fun z => ?_⟩
  by_cases hz : InSideNearCone z
  · exact scDepthEnds_nearGap ha ha₁ hb hab hh hz
  · exact houter z hz

end HlawkaSchatten.BelowExponent.Vertex
