# Verification

The [README](README.md) states the four results and how to check them. This file records
how each one was checked: the local checks, what Palomar (a public registry of
machine-checked Lean proofs) registered, what the trusted code contains, where each proof
lives, and how to rerun the checks.

Each result has a *Challenge* and a *Solution*. The Challenge is a short Lean file that
imports only Mathlib and states the theorems with `sorry` in place of each proof; it is the
file to read to know what is claimed. The Solution states the same theorems and proves them
from the library under `HlawkaSchatten/`. *Comparator* (`lake comparator`) checks that the
Solution's theorems have exactly the Challenge's statements and use no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`, and has Lean's kernel recheck the proofs.

## Three things to know first

- **Comparator has not been rerun for results 1 and 2 under the current Lean, v4.37.0-rc1.**
  Their last local Comparator runs used Lean v4.33.0, at `79aa498`, and Palomar registered
  them on v4.33.0 and v4.35.0-rc2. The port to v4.37.0-rc1 (`41a24392`) edited all 42 existing
  library modules imported by those two Solutions and added two, `GapComparison/Defs` and
  `DiagonalConstruction/CoordinateNorm`; in their Challenges and Solutions it changed only the module headers,
  and commit `eaf7c111` later added the range p ≥ 256 to result 2's two titles. The README at `7016578d`
  reports that at `71290e0`, on 2026-11-27, they were rebuilt under v4.37.0-rc1 and passed
  their boundary audits (`scripts/check_boundary.py`), which check imports and axioms but do
  not compare statements.
- **65 above-exponent modules are unused.** 64 of the 1,094 under
  `HlawkaSchatten/AboveExponent/` sit outside every default target's imports, and since
  `eaf7c111` so does the folder's entry module `HlawkaSchatten/AboveExponent.lean`, because the
  Solution reaches `FullRange` through `AllExponents.BestConstant`. Default builds skip them and
  no result depends on them. One of them contains `decide +kernel` (see
  [Trust details](#trust-details)), so 245 modules in the folder contain it and 244 are imported
  by result 4. Below the critical exponent, the default targets also skip 583 modules since
  `0d2b260d` (next item).
- **Result 3's library changed after its registration.** Between the registered commit
  `7016578d` and `a69a255`, 150 below-exponent modules were added and 7 changed, splitting
  the vertex-corner (G3) certificate checks into smaller files to lower peak memory.
  `1701790b` reduced the facet strip to 8 of its 160 knot files and `0d2b260d` the vertex side
  to 102 of its 510 near-cone cells, through four new modules that use convexity across a
  range; they replace imports of 152 knot files, 408 cell files and 23 assembly modules.
  Its theorem, Challenge, Solution and Comparator configuration are unchanged. Result 4 uses
  this library: its theorem at the critical exponent, and its stable-law transfer for
  1 < p < p_W. So result 4's checks on `eaf7c111` (below) replayed the exported proofs from
  the changed modules; result 3's own Comparator check has not been repeated on them.

## Local checks

Each result passed a local comparison with Lean's kernel at the revision identified below.
For results 1–3 these checks predate changes to the library. Comparator rejected every
altered statement in the runs listed here. Results 3 and 4 also passed local independent
replays. These macOS runs used no Linux sandbox, so none reproduces Palomar's protected
environment. The November 27 and December 17 runs are reported on the same 16-core Apple M4
Max.

Comparator works on *exports*: the compiled declarations a theorem depends on, written to a
file by Lean's exporter. *Independent checkers* replay the Solution's export with separately
written kernels: NanoDa, con-ron and con-leche, which ship with recent Lean releases. A
*negative control* alters one Challenge statement and requires Comparator to reject the
mismatch, naming that theorem; it shows that Comparator catches a changed statement, not
that the altered statement is false.

| Result | Build toolchain, commit and date | Build | Comparator with Lean's kernel | Independent checkers | Negative control |
|---|---|---|---|---|---|
| Existence | v4.37.0-rc1, `71290e0`, 2026-11-27 | clean, in the 16 min 48 s full build | accepted on v4.33.0 at `79aa498`, 2026-09-22; no later local run recorded | none run locally | `m ≤ M` → `M < m`: rejected at `79aa498`, v4.33.0, 2026-09-22 |
| Construction | v4.37.0-rc1, `71290e0`, 2026-11-27 | clean, in the 16 min 48 s full build | accepted on v4.33.0 at `79aa498`, 2026-09-22; no later local run recorded | none run locally | `diagonal_hlawka_bound`: `p ≥ 256` → `p ≥ 255`: rejected at `79aa498`, v4.33.0, 2026-09-22 |
| Below the critical exponent | v4.37.0-rc1, `71290e0`, 2026-11-27 | clean, 16 min 48 s; maximum resident memory 8.3 GB | accepted, about 1 h 30 min (README at `7016578d`) | NanoDa: accepted, about 22 min (same source) | upper endpoint + 1: rejected |
| [Synthesis](verification/synthesis-eaf7c111.json) | v4.37.0-rc1, `eaf7c111`, 2026-12-18 | clean Solution build, 17 min 42 s; peak sampled sum of build processes' memory 16.0 GB | accepted, 1 h 4 min 4 s | con-ron: accepted, 20 min 44 s; NanoDa: accepted, 14 min 19 s | four controls, one per theorem: each rejected, naming its theorem |

The two build memory figures measure different things: the maximum resident memory that
`time` reports for result 3, and the peak sampled sum of all build processes' memory for
result 4. GB here means 10⁹ bytes, and a sampled peak can miss a short spike. In the receipt
summaries, `receipt_sha256` and `build_log_sha256` are the SHA-256 of the raw run receipt and
of the build's standard output.

**Existence and construction** · `79aa498` · 2026-09-22
- Comparator ran at upstream `8d84e67` with Lean's default kernel and the macOS development
  Landrun shim, a stand-in for Comparator's Linux sandbox. Palomar's own runs added NanoDa,
  and con-ron for the construction.

**Below the critical exponent**
- `verify_below_exponent.py --local` exported the Solution once (export SHA-256 prefix `ec6dbaad`)
  and ran both kernels and the negative control: 1 h 54 min 18 s in all, including the wrapper;
  the positive Comparator run, which includes both kernels, took 1 h 52 min 11 s; maximum
  resident memory 13.9 GB. A second run the same day took 1 h 50 min 0 s by its command log,
  maximum resident memory 13.8 GB (the wrapper log, `backtoback-20261127.log`, SHA-256 prefix
  `ad9ed4ec`, records 6,603 s). In the first run the altered Challenge was rejected in 31 s, as
  the README at `7016578d` records.
- The README at `7016578d` reports that at `71290e0` the three boundary audits, the
  certificate check `check.py` and Palomar's file rules passed, and the regenerated side
  samples and axis bank matched byte for byte.
- The registered commit `7016578d` changes only comments, documentation and preparation
  scripts relative to `71290e0`.
- Development builds before registration, from the 2026-11-23 rehearsal on, are tabulated in
  the [README at
  `7016578d`](https://github.com/savarin/hlawka-schatten/blob/7016578d181944149ce1c9887e48ad83f77827a8/README.md#verification).

**Synthesis**
- A summary of this run's receipt, without local paths, is in
  [verification/synthesis-eaf7c111.json](verification/synthesis-eaf7c111.json).
- The Solution was built from a fresh copy of the source at `eaf7c111`, with precompiled
  external dependencies, no reused project build files and 16 workers; the build includes
  the complete below-exponent proof.
- A load sampler took 549 samples about 15 seconds apart, from the start of the run to its end,
  and found no Lean-family process outside the run. It did not track non-Lean work.
- The local run followed the checker order of the
  [pinned preflight](.github/workflows/palomar-preflight.yml): source preparation, build,
  exports, Comparator with Lean's kernel, con-ron and advisory NanoDa, 1 h 59 min 48 s in all. Palomar's
  standard profile shares one 5.5-hour budget among setup, build, export and all checks.
  These are times on the M4 Max; Palomar's machines differ, so they do not predict its time.
- con-ron was the macOS build from Lean v4.37.0-rc2, the release whose con-ron Palomar uses
  for this toolchain, run with `--verified` and 2 jobs. NanoDa used 4 threads.
- After that run, a strict NanoDa replay, which treats any axiom outside the three as an
  error, accepted in 14 min 0 s. Four negative controls each altered one theorem of the
  Challenge and kept the Solution: K_p → K_p − 1 in `diagonal_hlawka_bound`, K_p ≤ C →
  K_p + 1 ≤ C in `diagonal_hlawka_sharp`, [1/2, 2] → [1/2, 1] in `cyclic_maximum_attained`
  and K_p → K_p − 1 in `real_hlawka_least`. Comparator rejected each at statement
  comparison, naming the altered theorem. Lean listed exactly `propext`, `Classical.choice`
  and `Quot.sound` for all four theorems. The run and these checks took 2 h 17 min 20 s in all.
- Peak sampled sum of process memory: Comparator and stock Lean combined 6.98 GB, con-ron
  4.61 GB, advisory NanoDa 5.62 GB. The Solution export is 1.76 GB, SHA-256 prefix `30ecc69e`.
- Relative to `0d2b260d`, `eaf7c111` states result 4 as four theorems: the construction's three
  diagonal statements with 256 ≤ p weakened to 1 ≤ p, and the least real constant written as
  K_p. It renames the Challenge, Solution and Comparator configuration, adds
  `HlawkaSchatten/AllExponents/ComplexDiagonal.lean` and two lemmas in `BestConstant.lean`,
  defines `diagonalSchattenNorm` in `DiagonalConstruction` as the Challenge does, and adds the
  range p ≥ 256 to result 2's two titles. Against the `0d2b260d` run, Comparator took 7.6% more
  time and con-ron 7.0% more; one run each cannot separate the added modules from
  run-to-run variation.
- The Challenge has SHA-256
  `0817f687c64987c1b084eb8003b25d463f98dc928ee4cdfd587a254a7c62e569`. The records commit on top
  of `eaf7c111` changes no Lean file.
- Separately, `scripts/check_boundary.py` ran on `eaf7c111` with Lean v4.37.0-rc1 from 15:19:14
  to 15:19:48 PST (34 s) and passed. It checks Comparator
  configuration keys and selected values; text searches for the Challenge's direct imports,
  `sorry` tokens and declarations and for the metadata fields; both modules build; and all
  four theorems use only the three permitted axioms. It does not compare statements; Comparator
  does.

**Synthesis: earlier checks of the two real statements**
These runs used Lean and NanoDa v4.37.0-rc1, and con-ron v4.37.0-rc2 where it ran. None of
them checked the four-statement Challenge.
- `0d2b260d`, 2026-12-18, the same two real theorems as `63734c5` after the facet-strip and
  vertex-side re-assembly: one continuous run in Palomar's checker order took 1 h 52 min 59 s,
  with Comparator and Lean's kernel accepting in 59 min 32 s, con-ron in 19 min 22 s and
  advisory NanoDa in 13 min 32 s; strict NanoDa accepted, the control changing only
  `hlawka_cyclic_above_exponent` (K_p → K_p − 1) was rejected,
  and both theorems' axioms were the three. Machine load was not sampled. The receipt summary
  is [verification/sharp-real-0d2b260d.json](verification/sharp-real-0d2b260d.json).
- `63734c5`, 2026-12-17, before the re-assembly: one continuous run in Palomar's checker order
  took 3 h 10 min 7 s, with Comparator and Lean's kernel accepting in 1 h 50 min 19 s, con-ron
  in 30 min 30 s and advisory NanoDa in 21 min 58 s; strict NanoDa accepted, the control changing only
  `hlawka_cyclic_above_exponent` (K_p → K_p − 1) was rejected, and both theorems' axioms were the three. A sampler detected other
  Lean processes in 6 of 852 samples and did not track non-Lean work. The receipt summary is
  [verification/sharp-real-63734c5.json](verification/sharp-real-63734c5.json).
- `a69a255`, 2026-12-17, when the least-constant theorem started at p ≥ 2 (Challenge SHA-256
  `d176252c…`): one continuous run in Palomar's checker order took 2 h 46 min 24 s, with
  Comparator and Lean's kernel accepting in 1 h 31 min 35 s, con-ron in 28 min 56 s and
  advisory NanoDa in 20 min 59 s; strict NanoDa accepted, the control changing only
  `hlawka_cyclic_above_exponent` (K_p → K_p − 1) was rejected,
  and both theorems' axioms were the three; 3 h 8 min 19 s in all, with no other Lean-family
  process seen in 745 samples, starting about 107 s into the run. The receipt summary is
  [verification/above-exponent-a69a255.json](verification/above-exponent-a69a255.json).
- `14cd76e5`, 2026-12-16, with the same toolchains: positive checks accepted; in the
  negative control only `hlawka_cyclic_above_exponent` changed (K_p → K_p − 1), and it was
  rejected. After con-ron accepted, an optional replay by macOS con-leche v4.37.0-rc2 (the
  checker Palomar falls back to when con-ron cannot decide) also accepted, in 49 min 22 s, outside
  the timed run; no fallback was needed, and con-leche did not run on later commits. Other
  Lean jobs ran during part of that run, so this file quotes no other times from it.
- An earlier certificate-route version (separate certificates on many small exponent
  intervals; `a44077be` to `c692cbe9`) was checked on `c692cbe9` with Lean v4.37.0-rc1,
  completed 2026-12-15: stock Lean and strict NanoDa accepted; in the negative control only
  `hlawka_cyclic_above_exponent` changed (K_p → K_p − 1), and it was rejected.

## Palomar records

Palomar registered three results, each at one commit; a registration covers only that
commit. For each, Palomar compiled the entry's Challenge, built its Solution, ran Comparator
with Lean's kernel and replayed the export with independent checkers. The README's Palomar
table links each Challenge as registered.

| Entry | Commit | Lean | Independent checkers listed | AI review | Record | Palomar's copy |
|---|---|---|---|---|---|---|
| Existence, PALOMAR-2026-09-07-000005 | `97c3363` | v4.33.0 | nanoda | no warnings | [JSON](https://data.palomar-registry.org/entries/PALOMAR-2026-09-07-000005-v1.json) | [snapshot](https://github.com/PalomarArchive/savarin--hlawka-schatten--2a35a3d9f959/tree/palomar/PALOMAR-2026-09-07-000005-v1/97c3363af2722dd6e94ce4d3ef749fab1efab6bf) |
| Construction, PALOMAR-2026-09-25-000006 | `1829591` | v4.35.0-rc2 | nanoda, con-ron | no warnings | [JSON](https://data.palomar-registry.org/entries/PALOMAR-2026-09-25-000006-v1.json) | [snapshot](https://github.com/PalomarArchive/savarin--hlawka-schatten--2a35a3d9f959/tree/palomar/PALOMAR-2026-09-25-000006-v1/1829591140522193a81ae721330e4d775c81123e) |
| Below the critical exponent, PALOMAR-2026-11-29-000084 | `7016578d` | v4.37.0-rc1 | nanoda | "neutral", no warnings | [JSON](https://data.palomar-registry.org/entries/PALOMAR-2026-11-29-000084-v1.json) | [snapshot](https://github.com/PalomarArchive/savarin--hlawka-schatten--2a35a3d9f959/tree/palomar/PALOMAR-2026-11-29-000084-v1/7016578d181944149ce1c9887e48ad83f77827a8) |

- An entry lists the independent checkers that accepted its export. When the third entry was
  registered, Palomar required NanoDa and replayed the export with con-ron, which could end
  inconclusive without blocking, though a con-ron rejection, unknown error or non-standard
  axiom blocked acceptance. From December 2026 it requires con-ron, lets con-leche decide
  when con-ron cannot, and runs NanoDa as an advisory check: only a NanoDa rejection blocks
  acceptance; running out of time or memory, a recognized size limit, a stack overflow, a
  decline or a skip is only a warning.
  The fourth result's local checks follow that order.
- Palomar's AI editorial review checks that each Lean statement matches its written
  description and that the result has a plausible research audience. It raised no warnings
  on any entry; on the first two it found no blocking problem, and the third records its
  outcome as "neutral". Palomar is a registry, not a journal: the review does not claim
  novelty and is not review by a human expert.
- The third entry's record gives the Challenge and Solution SHA-256 (prefixes `80e7c81c`
  and `abd9b0a4`); both files in this repository match them.
- Between `97c3363` and `1829591`, `ExistenceChallenge.lean` and `ExistenceSolution.lean`
  changed in comments only.

## Trust details

Each Solution proves its Challenge from the library and imports no Challenge, directly or
through the library. The counts are the project modules each Solution imports, itself
included, at `eaf7c111`.

| Result | Challenge | Solution | Theorems | Challenge lines (code / total) | Modules imported | Containing `decide +kernel` |
|---|---|---|---:|---:|---:|---:|
| Existence | [ExistenceChallenge.lean](ExistenceChallenge.lean) | [ExistenceSolution.lean](ExistenceSolution.lean) | 1 | 41 / 86 | 18 | 0 |
| Construction | [ConstructionDiagonalChallenge.lean](ConstructionDiagonalChallenge.lean) | [ConstructionDiagonalSolution.lean](ConstructionDiagonalSolution.lean) | 3 | 38 / 90 | 37 | 0 |
| Below the critical exponent | [ConstructionDiagonalBelowExponentChallenge.lean](ConstructionDiagonalBelowExponentChallenge.lean) | [ConstructionDiagonalBelowExponentSolution.lean](ConstructionDiagonalBelowExponentSolution.lean) | 1 | 29 / 71 | 3,687 | 2,883 |
| Synthesis | [ConstructionDiagonalSynthesisChallenge.lean](ConstructionDiagonalSynthesisChallenge.lean) | [ConstructionDiagonalSynthesisSolution.lean](ConstructionDiagonalSynthesisSolution.lean) | 4 | 54 / 117 | 4,755 | 3,127 |

What each Challenge defines besides its theorems (only the theorems contain `sorry`):
- **Existence:** `pairGap`, `tripleGap`, `pairGapSum`, `HasHlawkaConstant`,
  `singularValuePowerSum` and `schattenPNorm`.
- **Construction:** `pairGap`, `tripleGap`, `pairGapSum`, `HasHlawkaConstant`,
  `diagonalSchattenNorm` (through singular values) and K_p by an explicit formula and a
  compact supremum (`cyclicA`, `cyclicB`, `cyclicRatio`, `cyclicConstant`).
- **Below the critical exponent:** `pairGap`, `tripleGap`, `pairGapSum`, `HasHlawkaConstant`
  and the finite coordinate norm `lpNorm`.
- **Synthesis:** the same five as result 3, K_p by the same expressions as the construction (`cyclicA`,
  `cyclicB`, `cyclicRatio`, `cyclicConstant`), and the construction's `diagonalSchattenNorm`,
  word for word.

In `formalization.yaml`, read each alignment entry by its full `lean` name: the `namespace`
field fits only the first result's; the construction's names are in
`PalomarHlawkaSchatten.ConstructionDiagonal`, and results 3 and 4 use
`HlawkaSchatten.LpThreshold`. The construction's three alignment entries all assume p ≥ 256.

Results 3 and 4 rest on generated certificates: committed data that a Boolean checker
accepts, with a soundness proof that acceptance implies the mathematical bound.
`decide +kernel` has Lean's kernel itself run the checker, using its built-in arithmetic on
natural-number literals, so the computation is part of the proof, and every checker that
replays the Solution export checks it.
The table's last column counts the imported modules whose source contains `decide +kernel`;
the curvature-replay tactic's own file is among them, and 48 more below-exponent modules run
it through that tactic. The fourth result's count, 3,127, is result 3's 2,883 plus 244 of its
own, including the 35 corner-hull checks; `HlawkaSchatten/AllExponents/` and result 2's
modules add none.
- **The kernels check the certificate proofs.** No proof uses `native_decide` (which trusts
  compiled code), `Lean.ofReduceBool` or an added axiom, so Lean's kernel checks every
  certificate proof as the library builds, and the independent checkers check every
  certificate proof in the Solution export, without trusting the generators or the elaborator.
- **Optimized helpers.** Some below-exponent checkers' arithmetic goes through
  kernel-oriented helpers: Lean's `Int.*_k` operations, recursor-based lookups and table
  reads. Lemmas equate each helper with the readable operation it replaces, so the soundness
  proofs reason about the readable forms.
- **One `evalExpr` call site.** Result 3's vertex-curvature tactic, the library's only
  `unsafe` definition, uses `evalExpr` at elaboration time to compute witness tables, and the
  kernel checks the resulting certificates
  ([witness replay](HlawkaSchatten/BelowExponent/Vertex/CurvatureReplay.lean)). Result 4's own
  modules contain no `evalExpr` call.

## Where the proofs live

One Lake library, `HlawkaSchatten`, holds all four proofs.
[BLUEPRINT.md § Code mapping](BLUEPRINT.md#code-mapping) maps each step to its modules and
main declarations.
- **Existence:** the top-level modules of `HlawkaSchatten/` and `GapComparison/Defs`, closing in
  [Classification](HlawkaSchatten/Classification.lean).
  Erratum: the comment on `scalarRatio_eq_explicit` in `ScalarRatio.lean` writes t^{p/2}
  in the denominator; the theorem uses the signed power sgn(t)|t|^{p/2}, which can differ for
  t < 0 (at p = 4, t = −1 the comment's denominator is 0 and the theorem's is 16). The
  comment is left unchanged.
- **Construction:** `HlawkaSchatten/DiagonalConstruction/`, assembled by
  [DiagonalConstruction.lean](HlawkaSchatten/DiagonalConstruction.lean). Three construction
  submodules directly import existence modules: `Basic` imports `GapComparison`,
  `ScalarBounds` imports `ScalarBregman` and `DiagonalNorm` imports `HermitianDilation`, for
  the gap definitions, the convexity of |t|^p and the spectral trace identity. The
  construction imports neither `Final` nor `Classification`, so the existence theorem is not
  a premise.
- **Below the critical exponent:** `HlawkaSchatten/BelowExponent/`.
  [RouteT](HlawkaSchatten/BelowExponent/RouteT.lean) reduces the endpoint to the scalar row
  inequality via norming and Klee's intersection lemma; `Coverage` proves that the eleven
  regions cover ordered profiles with all four weights positive;
  [RegionalCertificates](HlawkaSchatten/BelowExponent/RegionalCertificates.lean) assembles the
  eleven cases, using `FSlabRuns` on the facet strip and taking the vertex middle, band and
  side bounds as hypotheses; [Complete](HlawkaSchatten/BelowExponent/Complete.lean) supplies them, the side
  bound from `Vertex/SideCutCorners/DepthEndsComplete`, and applies `Assembly`, which adds the
  Euclidean case and the stable-law transfer, to give the Solution its theorem.
  Note: the tangent-certificate comments "alpha-70" and "c1" (`Tangent/Checker.lean`,
  `Tangent/Sound.lean`) are historical development labels; [formalization.yaml](formalization.yaml)
  gives the public account of contributions.
  [Region and import map](BLUEPRINT.md#below-exponent-proof-library)
- **Synthesis:** `HlawkaSchatten/AboveExponent/` and
  `HlawkaSchatten/AllExponents/`. [FullRange](HlawkaSchatten/AboveExponent/FullRange.lean)
  joins `FiniteRange` (p_W < p ≤ 17/4) and `UpperRay.RayActualCloseV2` (p ≥ 17/4), and uses
  the third result at p_W. Its `least_constant` theorem covers p ≥ 2 and n ≥ 3.
  [BestConstant](HlawkaSchatten/AllExponents/BestConstant.lean) extends this to p ≥ 1 and
  n ≥ 3. At p = 1 the proof sums the one-dimensional inequality. For 1 < p < p_W it transfers
  the bound down from p_W. At p_W it uses the third result directly, and above p_W it applies
  `FullRange.least_constant`. In `BestConstant`, `real_hlawka_least` writes the least constant as K_p.
  [ComplexDiagonal](HlawkaSchatten/AllExponents/ComplexDiagonal.lean) carries the real bound to
  complex diagonal matrices by the construction's circle averaging and proves the three
  diagonal statements for p ≥ 1. The Solution imports `AllExponents.BestConstant` and
  `AllExponents.ComplexDiagonal` and applies their four theorems.
  [Module table](BLUEPRINT.md#above-exponent-proof-library)
  Erratum: `FullRange.lean`'s module heading says "for every finite real exponent"; its
  theorems need p ≥ p_W for the bound and p ≥ 2 with dimension at least three for the least
  constant. The Challenge's least-constant statement, for p ≥ 1, is proved in
  `AllExponents.BestConstant`. The heading is left as checked at `a69a255`.
  Erratum: in `AllExponents` the comments "Target 1" through "Target 4" label earlier library
  goals, and "Target 4" is conditional. The synthesis solution proves the complex statements
  without those hypotheses.
  Erratum: in `AboveExponent/Reduction/Attainment.lean`, the heading's "a quotient below one
  stays away from the zero triple gap" holds for quotients at most a fixed c < 1; the proof
  takes c = (λ + 1)/2, where λ is the infimum (`sharpReciprocal p`).
  Erratum: in `AboveExponent/FiniteRange.lean`, the heading's "three closed cuts" are the
  exponent ranges ending at 16/5, 17/5 and 17/4, and the first excludes p_W:
  `reciprocal_lower` needs p > p_W, and `cyclic_hlawka` covers p = p_W with result 3's
  theorem.
  Note: in `AboveExponent`, "first99" and "original309" name earlier groups of cells, and
  "Appendix Q6" refers to the written upper-ray argument outside this repository. The phrase
  "original native predecessors" in `FirstRange.lean` adds no external build step: the imports
  are in the source tree. The source-template correspondence beyond the primitive operations of
  `Checks/SourceTemplateCompilerPrimitives.lean` is in `Checks/SourceTemplateExpressionCorrectness.lean`
  and `Checks/SourceTemplateProgramCorrectness.lean`.

## Running the checks

The README's six commands fetch Mathlib's build cache, build the default targets and run the
boundary audit, `check_boundary.py`, on each Comparator configuration. The audit checks the
Comparator configuration's keys and selected values. By text search on the Challenge, which
can also match comments, it restricts direct imports to Lean and Mathlib, checks that the
Challenge contains as many `sorry` tokens as selected theorems, and checks that each
selected theorem's short name appears in a `theorem` or `lemma` declaration. It then builds
the Challenge and Solution and checks each theorem's axioms against the permitted three. It
does not compare statements; Comparator does. (The metadata's zero `sorry` count refers to
the Solutions and the library.)

The negative controls:
- **Existence and construction:** `bash scripts/negative_control.sh comparator-existence.json`
  and `… comparator-construction-diagonal.json`, on a clean disposable checkout. The script
  checks the baseline, edits one statement in place and requires a nonzero exit with either a
  named mismatch or a legacy `FAIL <theorem>` line; only the explicit mismatch shows that the
  rejection came at statement comparison. On a normal shell exit the trap copies the original
  source back and attempts to rebuild the Challenge.
- **Below the critical exponent:** `uv run --python 3.11 python scripts/verify_below_exponent.py --output
  /tmp/hlawka-below-verification`. After the boundary audit it
  builds and exports the original and the altered Challenge under the output directory, then
  exports the Solution once. Comparator compares each Challenge with the one Solution export;
  only the matching comparison goes on to Lean's kernel and four-thread NanoDa. It
  writes logs, hashes and a receipt to a new directory; on a trusted macOS checkout, `--local`
  runs Comparator without its sandbox. Given this configuration, `negative_control.sh` runs
  this script.
- **Synthesis:** this repository has no command for its export replays or its four
  negative controls. They ran from scripts kept outside it, because `negative_control.sh` accepts only
  the first three configurations.

`negative_control.sh` calls `run_comparator.sh`, which runs `lake comparator`. Setting
`COMPARATOR` and `LEAN4EXPORT` together selects a standalone Comparator and exporter; with
those set, `FAKE_LANDRUN` can name a macOS development Landrun shim for an unsandboxed smoke
test, which does not reproduce Palomar's protected environment.
`verify_below_exponent.py` ignores these variables and uses the pinned toolchain. Palomar
writes its own protected configuration and does not act on the `enable_nanoda` field that
the two older Comparator configurations keep.

The [below-exponent guide](scripts/certificates/README.md) covers all eleven regions. Its main
command checks 2,342 whole generated files, the G3 head tables and hashes of retained inputs;
separate commands reconstruct sample side certificates and the shared axis bank. The
[above-exponent guide](scripts/certificates/above-exponent/README.md) covers 505 generated files
in 42 jobs, including 157 split below-exponent files. These are source comparisons; the
kernel checks the resulting proofs.

## CI and preflight

The manual [CI workflow](.github/workflows/build.yml) has seven jobs: one builds the base
targets and the smaller below-exponent certificate groups, five build the largest groups in
parallel, and the last builds the remaining default targets and runs all four boundary
audits. The nine default targets reach 4,772 of the 5,420 project modules. The other 648
comprise 65 above-exponent modules and 583 below-exponent modules dropped from the default
imports in `1701790b` and `0d2b260d`. Manual CI still builds 581 of the latter: the base job
builds 157, `side-cone-a` 213 and `side-cone-b` 211. The README at `7016578d`, before the fourth proof, estimated a
full run at about 13 runner-hours; no timing of the current workflow is recorded.

A second workflow, also started by hand, runs Palomar's own
[preflight](.github/workflows/palomar-preflight.yml) pipeline for the fourth result, pinned
to PalomarSubmission commit `371b1027`. Its report is advisory and is not a submission.
