/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.Vertex.SideConeFastJoin
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell0
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell4
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell8
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell12
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell16
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell20
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell24
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell28
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell32
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell36
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell40
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell44
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell48
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell52
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell56
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell60
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell64
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell68
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell72
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell76
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell80
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell84
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell88
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell92
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell96
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell100
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell104
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell108
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell112
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell116
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell120
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell124
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell128
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell132
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell136
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell140
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell144
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell148
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell152
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell156
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell160
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell164
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell168
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell172
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell176
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell180
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell184
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell188
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell192
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell196
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell200
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell309
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell313
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell317
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell321
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell325
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell329
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell333
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell337
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell341
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell345
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell349
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell353
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell357
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell361
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell365
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell369
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell373
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell377
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell381
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell385
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell389
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell393
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell397
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell401
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell405
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell409
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell413
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell417
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell421
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell425
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell429
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell433
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell437
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell441
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell445
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell449
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell453
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell457
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell461
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell465
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell469
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell473
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell477
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell481
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell485
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell489
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell493
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell497
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell501
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell505
public import HlawkaSchatten.BelowExponent.Vertex.SideConeCoarseData.Cell509

/-!
# The side near cone at the two end depths

The original near-cone cells of the first depth layer `[0, 1/40]` (cells `4j`) and the last
layer `[13/80, 1/6]` (cells `309 + 4j`), for the 51 direction columns `j`, interleaved in the
order of `scParameterFamily scDepthEnds`. Each record reuses the generated cell and its checked
`Near` theorem unchanged.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false

@[expose] public section

namespace HlawkaSchatten.BelowExponent.Vertex

/-- The two depth layers that contain `η = 0` and `η = 1/6`. -/
def scDepthEnds : List RatBounds := [⟨0, 1/40⟩, ⟨13/80, 1/6⟩]

def scDepthEndsGrid : List SideFastCellCertificate := [
  ⟨scCoarseProd0Cell, scCoarseProd0Near⟩,
  ⟨scCoarseProd309Cell, scCoarseProd309Near⟩,
  ⟨scCoarseProd4Cell, scCoarseProd4Near⟩,
  ⟨scCoarseProd313Cell, scCoarseProd313Near⟩,
  ⟨scCoarseProd8Cell, scCoarseProd8Near⟩,
  ⟨scCoarseProd317Cell, scCoarseProd317Near⟩,
  ⟨scCoarseProd12Cell, scCoarseProd12Near⟩,
  ⟨scCoarseProd321Cell, scCoarseProd321Near⟩,
  ⟨scCoarseProd16Cell, scCoarseProd16Near⟩,
  ⟨scCoarseProd325Cell, scCoarseProd325Near⟩,
  ⟨scCoarseProd20Cell, scCoarseProd20Near⟩,
  ⟨scCoarseProd329Cell, scCoarseProd329Near⟩,
  ⟨scCoarseProd24Cell, scCoarseProd24Near⟩,
  ⟨scCoarseProd333Cell, scCoarseProd333Near⟩,
  ⟨scCoarseProd28Cell, scCoarseProd28Near⟩,
  ⟨scCoarseProd337Cell, scCoarseProd337Near⟩,
  ⟨scCoarseProd32Cell, scCoarseProd32Near⟩,
  ⟨scCoarseProd341Cell, scCoarseProd341Near⟩,
  ⟨scCoarseProd36Cell, scCoarseProd36Near⟩,
  ⟨scCoarseProd345Cell, scCoarseProd345Near⟩,
  ⟨scCoarseProd40Cell, scCoarseProd40Near⟩,
  ⟨scCoarseProd349Cell, scCoarseProd349Near⟩,
  ⟨scCoarseProd44Cell, scCoarseProd44Near⟩,
  ⟨scCoarseProd353Cell, scCoarseProd353Near⟩,
  ⟨scCoarseProd48Cell, scCoarseProd48Near⟩,
  ⟨scCoarseProd357Cell, scCoarseProd357Near⟩,
  ⟨scCoarseProd52Cell, scCoarseProd52Near⟩,
  ⟨scCoarseProd361Cell, scCoarseProd361Near⟩,
  ⟨scCoarseProd56Cell, scCoarseProd56Near⟩,
  ⟨scCoarseProd365Cell, scCoarseProd365Near⟩,
  ⟨scCoarseProd60Cell, scCoarseProd60Near⟩,
  ⟨scCoarseProd369Cell, scCoarseProd369Near⟩,
  ⟨scCoarseProd64Cell, scCoarseProd64Near⟩,
  ⟨scCoarseProd373Cell, scCoarseProd373Near⟩,
  ⟨scCoarseProd68Cell, scCoarseProd68Near⟩,
  ⟨scCoarseProd377Cell, scCoarseProd377Near⟩,
  ⟨scCoarseProd72Cell, scCoarseProd72Near⟩,
  ⟨scCoarseProd381Cell, scCoarseProd381Near⟩,
  ⟨scCoarseProd76Cell, scCoarseProd76Near⟩,
  ⟨scCoarseProd385Cell, scCoarseProd385Near⟩,
  ⟨scCoarseProd80Cell, scCoarseProd80Near⟩,
  ⟨scCoarseProd389Cell, scCoarseProd389Near⟩,
  ⟨scCoarseProd84Cell, scCoarseProd84Near⟩,
  ⟨scCoarseProd393Cell, scCoarseProd393Near⟩,
  ⟨scCoarseProd88Cell, scCoarseProd88Near⟩,
  ⟨scCoarseProd397Cell, scCoarseProd397Near⟩,
  ⟨scCoarseProd92Cell, scCoarseProd92Near⟩,
  ⟨scCoarseProd401Cell, scCoarseProd401Near⟩,
  ⟨scCoarseProd96Cell, scCoarseProd96Near⟩,
  ⟨scCoarseProd405Cell, scCoarseProd405Near⟩,
  ⟨scCoarseProd100Cell, scCoarseProd100Near⟩,
  ⟨scCoarseProd409Cell, scCoarseProd409Near⟩,
  ⟨scCoarseProd104Cell, scCoarseProd104Near⟩,
  ⟨scCoarseProd413Cell, scCoarseProd413Near⟩,
  ⟨scCoarseProd108Cell, scCoarseProd108Near⟩,
  ⟨scCoarseProd417Cell, scCoarseProd417Near⟩,
  ⟨scCoarseProd112Cell, scCoarseProd112Near⟩,
  ⟨scCoarseProd421Cell, scCoarseProd421Near⟩,
  ⟨scCoarseProd116Cell, scCoarseProd116Near⟩,
  ⟨scCoarseProd425Cell, scCoarseProd425Near⟩,
  ⟨scCoarseProd120Cell, scCoarseProd120Near⟩,
  ⟨scCoarseProd429Cell, scCoarseProd429Near⟩,
  ⟨scCoarseProd124Cell, scCoarseProd124Near⟩,
  ⟨scCoarseProd433Cell, scCoarseProd433Near⟩,
  ⟨scCoarseProd128Cell, scCoarseProd128Near⟩,
  ⟨scCoarseProd437Cell, scCoarseProd437Near⟩,
  ⟨scCoarseProd132Cell, scCoarseProd132Near⟩,
  ⟨scCoarseProd441Cell, scCoarseProd441Near⟩,
  ⟨scCoarseProd136Cell, scCoarseProd136Near⟩,
  ⟨scCoarseProd445Cell, scCoarseProd445Near⟩,
  ⟨scCoarseProd140Cell, scCoarseProd140Near⟩,
  ⟨scCoarseProd449Cell, scCoarseProd449Near⟩,
  ⟨scCoarseProd144Cell, scCoarseProd144Near⟩,
  ⟨scCoarseProd453Cell, scCoarseProd453Near⟩,
  ⟨scCoarseProd148Cell, scCoarseProd148Near⟩,
  ⟨scCoarseProd457Cell, scCoarseProd457Near⟩,
  ⟨scCoarseProd152Cell, scCoarseProd152Near⟩,
  ⟨scCoarseProd461Cell, scCoarseProd461Near⟩,
  ⟨scCoarseProd156Cell, scCoarseProd156Near⟩,
  ⟨scCoarseProd465Cell, scCoarseProd465Near⟩,
  ⟨scCoarseProd160Cell, scCoarseProd160Near⟩,
  ⟨scCoarseProd469Cell, scCoarseProd469Near⟩,
  ⟨scCoarseProd164Cell, scCoarseProd164Near⟩,
  ⟨scCoarseProd473Cell, scCoarseProd473Near⟩,
  ⟨scCoarseProd168Cell, scCoarseProd168Near⟩,
  ⟨scCoarseProd477Cell, scCoarseProd477Near⟩,
  ⟨scCoarseProd172Cell, scCoarseProd172Near⟩,
  ⟨scCoarseProd481Cell, scCoarseProd481Near⟩,
  ⟨scCoarseProd176Cell, scCoarseProd176Near⟩,
  ⟨scCoarseProd485Cell, scCoarseProd485Near⟩,
  ⟨scCoarseProd180Cell, scCoarseProd180Near⟩,
  ⟨scCoarseProd489Cell, scCoarseProd489Near⟩,
  ⟨scCoarseProd184Cell, scCoarseProd184Near⟩,
  ⟨scCoarseProd493Cell, scCoarseProd493Near⟩,
  ⟨scCoarseProd188Cell, scCoarseProd188Near⟩,
  ⟨scCoarseProd497Cell, scCoarseProd497Near⟩,
  ⟨scCoarseProd192Cell, scCoarseProd192Near⟩,
  ⟨scCoarseProd501Cell, scCoarseProd501Near⟩,
  ⟨scCoarseProd196Cell, scCoarseProd196Near⟩,
  ⟨scCoarseProd505Cell, scCoarseProd505Near⟩,
  ⟨scCoarseProd200Cell, scCoarseProd200Near⟩,
  ⟨scCoarseProd509Cell, scCoarseProd509Near⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scDepthEndsGrid_cells :
    scDepthEndsGrid.map SideFastCellCertificate.cell = scParameterFamily scDepthEnds := by
  decide +kernel

theorem scDepthEnds_rows : ∀ c ∈ scParameterFamily scDepthEnds, ∀ row ∈ sideRowGrid,
    SideConeOn c (sideURange row.1) (sideVRange row.2) := by
  intro c hc
  rw [← scDepthEndsGrid_cells] at hc
  obtain ⟨P, _, hp⟩ := List.mem_map.mp hc
  subst c
  exact P.rows

end HlawkaSchatten.BelowExponent.Vertex
