# Reproducing the below-exponent certificates

Lean reads the committed witnesses and proves their bounds. The generators below provide a separate check of where those witnesses came from. Run the commands from the repository root with Python 3.11 or later and the Lean toolchain in `lean-toolchain`.

The full-module emitters use [`layout.py`](layout.py) to match the committed files' licence header, one-line description naming the region and the generating script, and elaboration settings before comparison. The head-table check compares only the generated declarations inside `G3HeadDataCore.lean`.

| Region | Checked input and reproduction | Where the real inequality is proved |
|---|---|---|
| Bulk E2 and center | `bulk-tables` reproduces the fine power table and the subdivision tree. `e2` emits 167 Lean modules certifying all 167 cells of the retained tangent cover. The center has an analytic covariance bound. | [Bulk reduction](../../HlawkaSchatten/BelowExponent/AdaptiveCoverage.lean#L36) · [assembly](../../HlawkaSchatten/BelowExponent/RegionalCertificates.lean#L55) |
| Facet interior | `facet-interior` reads three retained prism records and emits 235 modules. | [Interior](../../HlawkaSchatten/BelowExponent/FacetArchive/Complete.lean) |
| Edge junction | Joins the balanced edge limit to its overlap estimate. The source manifest below pins these inputs. | [Edge junction](../../HlawkaSchatten/BelowExponent/BalancedJunctions.lean) |
| Balanced edge G1 | The committed rational witnesses supply 26 blocks of 64 triples. The slab emitter writes all 13 kernel-check modules, and `g1/emit_ordinates.py` packs the signed G1 ordinates of `G1CompactDataCore.lean` into `G1CompactOrdinateTable.lean` without changing their values. | [Balanced edge](../../HlawkaSchatten/BelowExponent/G1Complete.lean) |
| Facet strip F | `fslab` computes the rational schedule and emits 165 modules using the fine power table. Since `1701790b` the proof imports only the 8 knot files at the ends of the four constant-weight runs; convexity in length covers the rest. | [Strip](../../HlawkaSchatten/BelowExponent/FSlabRuns.lean) |
| Deep facet G2 | `facet-g2` emits 80 modules from the retained upper and tip prism witnesses. | [Deep facet](../../HlawkaSchatten/BelowExponent/FacetG2/Complete.lean) |
| Vertex middle VC | `vertex` emits the root and curvature records and the direct point decisions. | [Vertex middle](../../HlawkaSchatten/BelowExponent/Vertex/CurvatureCut/VcComplete.lean) |
| Vertex band VC | Uses the same curvature proof and point bounds as the middle. | [Vertex band](../../HlawkaSchatten/BelowExponent/Vertex/CurvatureCut/VcComplete.lean) |
| Vertex side SC | `vertex` emits the original side assembly and shared inputs. Lean-assisted samples reconstruct an outer point, a complete near-cone cell and the shared axis bank. Since `0d2b260d` the proof keeps the full outer checks and uses 102 of the 510 near-cone cells, from the two end layers, interpolating the witnesses in normalized depth. | [Vertex side](../../HlawkaSchatten/BelowExponent/Vertex/SideCutCorners/DepthEndsComplete.lean) |
| Vertex edge | Reuses the balanced edge limit and the head, low and side charts at the vertex. | [Vertex edge](../../HlawkaSchatten/BelowExponent/G3EdgeComplete.lean) |
| Vertex corner G3 | The recorded central-chart plans reproduce all 1,427 central-chart files: the 1,307 middle and upper patch files and their 120 power tables. They choose ratio charts with a physical remainder on 78 patches. Integer powers reproduce the 2,049 power bounds and 50 ratio rows in the head. | [Vertex corner](../../HlawkaSchatten/BelowExponent/G3Wider.lean) |

## Commands

To regenerate and byte-compare all 2,342 Python-emitted Lean files (901 facet, bulk and vertex outputs, the 13 G1 slabs and their ordinate table, and the 1,427 G3 central-chart files) and the G3 head table, run the first command (the guide at `7016578d` estimated about two minutes). The remaining commands isolate individual families, pin the junction inputs and reproduce a Lean-assisted side witness.

```sh
python3 scripts/certificates/check.py
python3 scripts/certificates/facet-vertex/emit.py e2 --output /tmp/hlawka-e2
python3 scripts/certificates/g3/central_chart.py --check HlawkaSchatten/BelowExponent/G3PCutBands
python3 scripts/certificates/g3/head_literals.py --check HlawkaSchatten/BelowExponent/G3HeadDataCore.lean
mkdir -p /tmp/hlawka-g1
python3 scripts/certificates/g1/emit_slabs.py /tmp/hlawka-g1 0 1 2 3 4 5 6 7 8 9 10 11 12
diff -r /tmp/hlawka-g1 HlawkaSchatten/BelowExponent/G1CompactSlabs
python3 scripts/certificates/g1/emit_ordinates.py --check
shasum -a 256 -c scripts/certificates/regional-inputs.sha256
lake build HlawkaSchatten.BelowExponent.BalancedJunctions HlawkaSchatten.BelowExponent.G3EdgeComplete
python3 scripts/certificates/facet-vertex/side_sample.py 0
```

The [facet and vertex guide](facet-vertex/README.md) lists each family and its inputs. The [central and head guide](g3/README.md) describes the G3 witness format. The [proof guide](../../BLUEPRINT.md#below-exponent-proof-library) maps each certificate to its theorem and the final assembly.
