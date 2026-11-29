# Dimension-independent Hlawka constants for Schatten norms

[![Palomar entry PALOMAR-2026-09-07-000005 (existence)](https://img.shields.io/badge/Palomar_%C2%B7_existence-PALOMAR--2026--09--07--000005-0b7285)](https://palomar-registry.org/entry?id=PALOMAR-2026-09-07-000005&version=1)
[![Palomar entry PALOMAR-2026-09-25-000006 (construction)](https://img.shields.io/badge/Palomar_%C2%B7_construction-PALOMAR--2026--09--25--000006-0b7285)](https://palomar-registry.org/entry?id=PALOMAR-2026-09-25-000006&version=1)

This project formalizes three results on Hlawka's inequality in Lean 4
against Mathlib. **Existence.** A finite dimension-independent Hlawka
constant exists for every 1 < p < ∞, and none exists at either endpoint.
**Construction.** For complex diagonal matrices of size at least three
and every real p ≥ 256, the sharp constant is an explicit cyclic maximum K_p.
**Constant one below the critical exponent.** In every finite-dimensional
real ℓ_p space, Hlawka's inequality holds with constant one for
2 ≤ p ≤ p_W = log(3)/log(3/2) ≈ 2.7095. A classical example shows that it
fails above p_W in dimension three and higher; that converse is not
formalized here. Palomar, a public registry of machine-checked Lean proofs,
lists the first two results. The third settles the below-exponent part of
a Prove2Me mission, whose other part remains open, and is not yet registered.
[Palomar records](#palomar-registry)

## Main results

Existence, stated in [ExistenceChallenge.lean](ExistenceChallenge.lean):

- `PalomarHlawkaSchatten.dimension_independent_hlawka_constant_for_schatten_norms`:
  for every real p > 1 there are 0 < m ≤ M such that M / m is a Hlawka
  constant for the Schatten p-norm on linear maps between any
  finite-dimensional complex inner product spaces; no constant exists for
  the trace norm on 2 × 2 operators or the operator norm on 3 × 3
  matrices.

Construction, stated in
[ConstructionDiagonalChallenge.lean](ConstructionDiagonalChallenge.lean)
(namespace `PalomarHlawkaSchatten.ConstructionDiagonal`), for every real
p ≥ 256:

- `diagonal_hlawka_bound`: K_p is a Hlawka constant for the Schatten
  p-norm on complex diagonal matrices of every size;
- `diagonal_hlawka_sharp`: from size three up, no smaller constant works;
- `cyclic_maximum_attained`: some t ∈ [1/2, 2] attains K_p.

Constant one below the critical exponent, stated in
[ConstructionDiagonalBelowExponentChallenge.lean](ConstructionDiagonalBelowExponentChallenge.lean)
(namespace `HlawkaSchatten.LpThreshold`):

- `hlawka_holds_below_exponent` proves that for every real exponent
  2 ≤ p ≤ log(3)/log(3/2) and every natural dimension n, all triples
  x, y, z in real ℓ_pⁿ satisfy

  ```text
  ‖x+y‖ₚ + ‖y+z‖ₚ + ‖z+x‖ₚ ≤ ‖x‖ₚ + ‖y‖ₚ + ‖z‖ₚ + ‖x+y+z‖ₚ.
  ```

  The quantifiers include dimension zero and zero vectors.
  [Solution](ConstructionDiagonalBelowExponentSolution.lean) ·
  [Prove2Me statement](https://prove2.me/missions/Sharp_diagonal_Hlawka_constants%3A_lower_the_cutoff_to_2)

## Palomar registry

Palomar checked the following two entries at their respective commits.

| Result | Entry | Registered | Commit | Statements checked | Independent checkers |
|---|---|---|---|---|---|
| Existence | [PALOMAR-2026-09-07-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-09-07-000005&version=1), version 1 | 2026-09-07 | [`97c3363`](https://github.com/savarin/hlawka-schatten/tree/97c3363af2722dd6e94ce4d3ef749fab1efab6bf) | [1 theorem](https://github.com/savarin/hlawka-schatten/blob/97c3363af2722dd6e94ce4d3ef749fab1efab6bf/ExistenceChallenge.lean) | nanoda |
| Construction | [PALOMAR-2026-09-25-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-09-25-000006&version=1), version 1 | 2026-09-25 | [`1829591`](https://github.com/savarin/hlawka-schatten/tree/1829591140522193a81ae721330e4d775c81123e) | [3 theorems](https://github.com/savarin/hlawka-schatten/blob/1829591140522193a81ae721330e4d775c81123e/ConstructionDiagonalChallenge.lean) | nanoda, con-ron |

The theorem links open each Challenge file as registered. Between
`97c3363` and `1829591`, `ExistenceChallenge.lean` and
`ExistenceSolution.lean` changed in comments only.

For each entry, Palomar rebuilt the project at that entry's commit in a
sandbox. It confirmed that the Solution file (`ExistenceSolution.lean`,
`ConstructionDiagonalSolution.lean`) proves exactly the statements in its
Challenge (see [Trust boundary](#trust-boundary)), using no axioms beyond
`propext`, `Quot.sound` and `Classical.choice`. It then rechecked the
proofs with Lean's kernel and the independently written checkers in the
table. The construction entry lists two because it was checked on Lean
v4.35.0-rc2, which ships both; the existence entry was checked on v4.33.0.

Palomar's AI editorial review found no blocking problem and raised no
warnings on either entry. That review checks that each Lean statement
matches its written description and that the result has a plausible
research audience. Palomar is a registry, not a journal: the review does
not claim novelty and is not review by a human expert.

Each registration covers only the listed commit and its pinned
dependencies.

- Machine-readable records:
  [PALOMAR-2026-09-07-000005-v1.json](https://data.palomar-registry.org/entries/PALOMAR-2026-09-07-000005-v1.json),
  [PALOMAR-2026-09-25-000006-v1.json](https://data.palomar-registry.org/entries/PALOMAR-2026-09-25-000006-v1.json)
- Palomar's preserved copies of the source:
  [existence snapshot](https://github.com/PalomarArchive/savarin--hlawka-schatten--2a35a3d9f959/tree/palomar/PALOMAR-2026-09-07-000005-v1/97c3363af2722dd6e94ce4d3ef749fab1efab6bf),
  [construction snapshot](https://github.com/PalomarArchive/savarin--hlawka-schatten--2a35a3d9f959/tree/palomar/PALOMAR-2026-09-25-000006-v1/1829591140522193a81ae721330e4d775c81123e)

## The three results

Hlawka's inequality says that in an inner product space the triple
deficit N(x) + N(y) + N(z) − N(x + y + z) is at most the sum of the three
pair deficits N(x) + N(y) − N(x + y). For the Schatten p-norm it fails in
general. Audenaert and Kittaneh asked whether a multiplicative constant
C_p, independent of dimension, rescues it (arXiv:1201.5232, Section 8.2,
Problem 7), and noted that none exists at p = ∞.

The existence result answers their question. A finite constant exists for
every 1 < p < ∞, and none exists at either endpoint. The obstruction at
p = 1 is new: a rank-one projector family in dimension 2. The known
obstruction at p = ∞ is recorded with an explicit witness, the diagonal
matrices diag(−1, 1, 1), diag(1, −1, 1), diag(1, 1, −1). The proof yields
the admissible constant M_p / m_p but does not identify the smallest one.

The construction identifies the smallest constant in the commutative
case. For complex diagonal matrices of size at least three (equivalently,
complex ℓ_p spaces) and every real p ≥ 256, it is K_p: the largest ratio
of triple deficit to pair-deficit sum along the cyclic family
(−t, 1, 1), (1, −t, 1), (1, 1, −t) with t ∈ [1/2, 2]. The family's t = 1
member is the p = ∞ witness above, and the library proves
939p/2000 < K_p ≤ p, so the sharp diagonal constant grows linearly in p,
in line with the failure at p = ∞. Because diagonal matrices are
operators, every Hlawka constant for the Schatten p-norm on n × n complex
matrices with n ≥ 3 is at least K_p (immediate from the two Challenge
statements; not stated separately in Lean). The exponent cutoff p ≥ 256
is sufficient for the proof; no optimality of the cutoff is claimed.

In real ℓ_p spaces, the classical isometric embedding in L¹ gives
constant one for 1 ≤ p ≤ 2. The signed triple (−1, 1, 1), (1, −1, 1),
(1, 1, −1) has three pair sums of norm 2. Its three vectors and their sum
each have norm 3^(1/p), so its inequality is 6 ≤ 4 · 3^(1/p), which fails
exactly when p > p_W. Witsenhausen records this counterexample and credits
it to D. M. and M. F. Smiley (The polygonal inequalities, Amer. Math.
Monthly 71, 1964); he states it in the dual space, as p < log 3/log 2. In dimension three and higher, constant one therefore fails
for every p > p_W (Lee, Proposition 3.8). Neither classical fact is
formalized here.
[Witsenhausen, Corollary 1.2 and Proposition 2](https://doi.org/10.1090/S0002-9939-1973-0390916-0)

The third result fills the range between them. Lean proves constant one
for 2 ≤ p ≤ p_W in every finite dimension; spaces with this property are
called Hornich–Hlawka spaces.
- **Lee's conjecture.** At p = p_W in dimension three, this is Lee's
  Conjecture 4.9. Lee's Table 1 lists it as open, together with
  2 < p ≤ p_W in every dimension n ≥ 3.
- **Marinescu–Niculescu.** Their Problem 1 asks for a proof that no ℓ_p(3)
  with 2 < p ≤ ∞ is a Hornich–Hlawka space. The theorem answers it in the
  negative for 2 < p ≤ p_W.
- **The exact range.** Combined with the two classical facts above (not
  formalized), constant one holds for real ℓ_p in dimension at least three
  exactly when 1 ≤ p ≤ p_W.
- **Sharpness of one.** One is also the smallest admissible constant in
  positive dimension. The triple (x, −x, 0) with x ≠ 0 has a triple
  deficit equal to its pair-deficit sum. In dimension zero both deficits
  vanish.

[Marinescu–Niculescu, Problem 1](https://arxiv.org/abs/2407.03278) ·
[Lee, Proposition 3.8, Conjecture 4.9 and Table 1](https://arxiv.org/abs/2610.23785v1)

This repository does not determine the sharp constant for general
operators, the complex diagonal constant for 1 < p < 256, or the real
constant for p_W < p < 256. The Prove2Me mission also asks whether K_p
bounds every triple in real ℓ_p³ for p_W ≤ p ≤ 4. At p = p_W this follows
from the theorem here, since K_p ≥ 1; that step is not stated separately
in Lean. The Prove2Me theorem `HlawkaSchatten.DiagonalCutoff4.cutoff4`
covers p ≥ 4, and its proof is maintained outside this repository. The
interval p_W < p < 4 remains open.
[Prove2Me statement](https://prove2.me/missions/Sharp_diagonal_Hlawka_constants%3A_lower_the_cutoff_to_2) ·
[Proved cutoff-4 theorem](https://prove2.me/theorems/0ee0074e-f0be-4d07-89a9-f8012acf0199)

## How the proofs work

The existence proof compares the Bregman divergence of the scalar power
potential |t|^p / p with the squared distance between scalar Mazur
images. The quotient extends continuously and positively to the
compactified real line, so compactness gives constants 0 < m_p ≤ M_p.
The comparison uses the convexity of the power potential directly; it
does not invoke the Ball–Carlen–Lieb uniform convexity and smoothness
theorems that motivated the approach. Spectral overlap weights lift it to
operators, Hermitian dilation carries it to rectangular operators, and a
radial Mazur map into Hilbert–Schmidt space closes the argument with the
classical Hlawka inequality.

The construction argues by contradiction. It reduces a counterexample to
three real coordinates, confines it near the cyclic sign triple, where
the sharp deficit is convex, and averages over permutations to reach a
member of the cyclic family, which satisfies the bound by the definition
of K_p. Circle averaging passes from real to complex entries, and the
singular-value identity for diagonal operators turns the coordinate norm
into the Schatten norm. Triples of unequal norms are included; no
equal-norm reduction is assumed. The construction reuses the existence
library's gap definitions, the convexity of |t|^p and the spectral trace
identity, but not the existence theorem.

The third proof rests on the endpoint p = p_W, where the dual exponent
is q = log₂ 3, so 2^q = 3. It goes in stages:
1. **Four balls.** Lee's four-ball criterion turns the inequality for x, y,
   z and −(x + y + z) into a statement about four balls in the dual space
   ℓ_q: unit balls centred at half signed sums of norming functionals must
   share a point.
2. **Covering.** Klee's intersection lemma reduces that to covering a weight
   simplex by four convex sets.
3. **One chamber.** Symmetry reduces the simplex to one ordered chamber.
4. **Eleven regions.** The chamber is split into eleven regions, and a
   scalar row inequality is proved on each. The proofs are exact
   certificates that Lean checks: integer and dyadic arithmetic, with real
   powers enclosed by witnessed rational bounds. Separate charts and
   equality arguments handle the boundary, where margins vanish.
5. **Coverage.** Lean also proves that the regions cover the chamber.

[Lee, Theorem 4.10](https://arxiv.org/html/2610.23785v1#S4.Thmtheorem10) ·
[Klee (1951), (2.1)](https://doi.org/10.4153/CJM-1951-031-2)

For 2 < p < p_W, independent positive stable variables express the ℓ_p
norm as a scaled average of ℓ_{p_W} norms, so the endpoint inequality
passes to p by averaging. Lee uses this argument in dimension three
(Theorem 4.6 and Corollary 4.7). Molchanov and Nagel's Theorem 4.12 shows
that, for 1 ≤ p < r ≤ ∞, every norm that is a positive integral of
diagonally scaled ℓ_p norms also has such a representation with ℓ_r norms.
The Lean proof constructs the stable laws and carries out the averaging in
every finite dimension. At p = 2 the norm is Euclidean.
[Lee, Theorem 4.6](https://arxiv.org/html/2610.23785v1#S4.Thmtheorem6) ·
[Molchanov–Nagel, Theorem 4.12, with Lemma 4.9](https://arxiv.org/abs/1806.08036)

[BLUEPRINT.md](BLUEPRINT.md) gives the three proof routes step by step, the
explicit constants, and the import graph from each step to its Lean
modules.

## Novelty and audience

A search of the Marinescu–Niculescu survey (arXiv:2407.03278),
Audenaert–Kittaneh (arXiv:1201.5232) and its forward citations, and
recent Schatten-norm work through September 2026 found no prior proof of
the first two results. A further search on November 21, 2026 found no
resolution of Lee's Conjecture 4.9. For positive-dimensional real ℓ_p
spaces with p ∈ [1, 2], the sharp Hlawka constant is 1 via the classical
L^1 embedding; the novelty claim applies to p > 2. The proofs have not
been examined in depth by human experts; novelty of the ideas has not
been established. Cross-prover novelty has not been searched.

AI agents developed and reviewed the written argument, generated
certificates and formalized the third result under the author's
direction. The covering reduction and the bulk certificate were produced
with Claude Fable 5.2 (Anthropic) in a Claude Code session on
21 November 2026. Most of the roughly 4,100 modules in
`HlawkaSchatten/BelowExponent/` contain generated certificate data. A
case-insensitive search for Hlawka in the pinned Mathlib sources returned
no matches. Unlike the first two results, the third has had no Palomar
editorial review.

The audience is researchers in operator inequalities, noncommutative L_p
geometry, real ℓ_p geometry, and the formalization community working on
functional analysis in Lean/Mathlib.

## Trust boundary

Each result has a separate Mathlib-only Challenge and a Solution delegating
to the sorry-free proof library under `HlawkaSchatten/`.

| Challenge | Solution | Selected theorems | Definition holes |
|---|---|---:|---:|
| [ExistenceChallenge.lean](ExistenceChallenge.lean) | [ExistenceSolution.lean](ExistenceSolution.lean) | 1 | 0 |
| [ConstructionDiagonalChallenge.lean](ConstructionDiagonalChallenge.lean) | [ConstructionDiagonalSolution.lean](ConstructionDiagonalSolution.lean) | 3 | 0 |
| [ConstructionDiagonalBelowExponentChallenge.lean](ConstructionDiagonalBelowExponentChallenge.lean) | [ConstructionDiagonalBelowExponentSolution.lean](ConstructionDiagonalBelowExponentSolution.lean) | 1 | 0 |

The first two Challenges define the Schatten norm through Mathlib's
singular values. The high-exponent Challenge also specifies the
constant by an explicit formula and a compact supremum. The third
Challenge defines `pairGap`, `tripleGap`, `pairGapSum`,
`HasHlawkaConstant` and the finite coordinate norm `lpNorm` inline.
Only the selected Challenge theorems contain
deliberate `sorry` holes.

The third proof relies on large generated certificate families:
- **Kernel evaluation.** About 3,300 of its modules decide finite
  certificates with `decide +kernel`. Lean's kernel evaluates Boolean
  checkers on the committed data, using its built-in arithmetic on
  natural-number literals.
- **Nothing outside the kernel.** No proof uses `native_decide`,
  `Lean.ofReduceBool` or an added axiom, so the kernel and the independent
  checkers recheck every computation.
- **Optimized helpers.** The checkers' arithmetic goes through
  kernel-oriented helpers: Lean's `Int.*_k` operations, recursor-based
  lookups and table reads. Lemmas equate each helper with the readable
  operation it replaces, so the soundness proofs reason about the readable
  forms.
- **One elaboration-time computation.** The vertex-curvature tactic uses
  `evalExpr` at elaboration time to compute witness tables. Lean's kernel
  checks the resulting Boolean certificates.

[Witness replay](HlawkaSchatten/BelowExponent/Vertex/CurvatureReplay.lean)

- Imports: Mathlib only
- Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`

## Proof architecture

One Lake library, `HlawkaSchatten`, holds all three proofs. The existence proof
lives in `HlawkaSchatten/` and closes in `Classification`; the construction
lives in `HlawkaSchatten/DiagonalConstruction/`, assembled by
[HlawkaSchatten/DiagonalConstruction.lean](HlawkaSchatten/DiagonalConstruction.lean).
The construction imports three existence modules — `GapComparison`,
`ScalarBregman` and `HermitianDilation` — for the gap definitions, the
convexity of |t|^p and the spectral trace identity. It imports neither
`Final` nor `Classification`, so the existence theorem is not a premise.
[BLUEPRINT.md § Code mapping](BLUEPRINT.md#code-mapping) maps each proof
step to its modules and main declarations.

The modules under `HlawkaSchatten/BelowExponent/` prove the third result. `RouteT` reduces the
endpoint to the scalar row inequality via norming and Klee's
intersection lemma. `Coverage` gives the eleven regions, and
`RegionalCertificates` assembles their proofs. `Assembly` adds the
Euclidean case and the stable-law transfer. `Complete` supplies
the unconditional theorem to the Solution.
[Endpoint reduction](HlawkaSchatten/BelowExponent/RouteT.lean) ·
[Regional proofs](HlawkaSchatten/BelowExponent/RegionalCertificates.lean) ·
[Unconditional theorem](HlawkaSchatten/BelowExponent/Complete.lean) ·
[Region and import map](BLUEPRINT.md#below-exponent-proof-library)

## Build and verify

This branch pins Lean v4.37.0-rc1 and Mathlib at the matching revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The project has about 4,200
Lean modules, almost all of them in `HlawkaSchatten/BelowExponent/`, and
the third proof accounts for most of the build time.
- **Measured build.** A clean build of `71290e0`, the submitted revision, on
  November 27, 2026 on a 16-core Apple M4 Max, took 16 min 48 s, and its
  largest Lean process peaked at 8.3 GB.
- **Before the certificate rewrites.** On the same machine, a clean build of
  `59cee89` took 38 min 26 s, with the same peak.

Later builds are in the [verification table](#verification).

```bash
lake exe cache get
lake build
python3 scripts/check_boundary.py comparator-existence.json
python3 scripts/check_boundary.py comparator-construction-diagonal.json
python3 scripts/check_boundary.py comparator-construction-diagonal-below-exponent.json
```

For the first two results, the negative controls build an independently
strengthened Challenge and check that the toolchain's Comparator rejects it.

```bash
bash scripts/negative_control.sh comparator-existence.json
bash scripts/negative_control.sh comparator-construction-diagonal.json
```

The following command runs the complete below-exponent audit. It builds the
boundary, exports the Solution once, checks the original Challenge with
stock Lean and four-thread NanoDa, and compares the strengthened Challenge
with the same export. It writes logs, hashes and a verification receipt to
a new directory. On a trusted macOS checkout, add `--local` to use the
toolchain's unsandboxed development mode.

```bash
python3 scripts/verify_below_exponent.py --output /tmp/hlawka-below-verification
```

The [certificate guide](scripts/certificates/README.md) gives the input
manifests, regeneration commands and checking theorems for the eleven regions.

For the first two results, `negative_control.sh` calls
`run_comparator.sh`, which runs `lake comparator` by default. Setting
`COMPARATOR` and `LEAN4EXPORT` together selects a standalone Comparator
and a matching exporter instead. With those set, `FAKE_LANDRUN` can name
a macOS development Landrun shim for an unsandboxed local smoke test;
this does not reproduce the protected submission environment.

`verify_below_exponent.py` does not read these variables: it uses the
pinned toolchain's `leanexport` and `lake comparator`. Given the
below-exponent configuration, `negative_control.sh` runs that audit
instead.

Palomar runs its own checks, independently of these local settings; each
entry's record lists the tools its run used (see
[Palomar registry](#palomar-registry)). The two older configurations retain their original
`enable_nanoda` field. Palomar supplies its protected checker configuration.

## Verification

Each negative control checks the original Challenge, strengthens one theorem,
elaborates it and requires a rejection naming that specific theorem. The existence mutation replaces
`m ≤ M` with `M < m`; the diagonal mutation strengthens the range from
`p ≥ 256` to `p ≥ 255`. The two older controls restore the source and compiled Challenge on exit.
The third extends the upper endpoint by one and builds both versions
in temporary directories against the pinned dependencies. Its positive and
negative comparisons use the same Solution bytes.

`check_boundary.py` validates the closed Comparator schema, verifies
Mathlib-only direct imports, checks the deliberate sorry count, confirms
each selected declaration is present in the Challenge, and audits that each
selected declaration uses only the permitted axioms. The zero sorry count
in the metadata refers to the Solutions and proof library; the Challenges
deliberately contain sorry placeholders that the Solutions fill.

Validated locally on 2026-09-22: the full Lake build and both boundary/axiom
audits pass at `b3375b8` with Lean and Mathlib v4.35.0-rc2. The last Comparator
and negative-control runs on record passed at `79aa498` on v4.33.0 with
Comparator at upstream `8d84e67`, the macOS development Landrun shim, and
the default Lean kernel.

For the third result, the table lists the recorded builds and whole-export checks. All ran on
one 16-core Apple M4 Max.
- **Development revisions.** The first four rows precede this history. The rehearsal ran before a
  29-file repair of the vertex certificates. `84a09b7` and `fcf50cd` hold the repaired proof on
  Lean 4.36, in the development layout. `e3b1ab6` has the same proof files as `41a2439` up to
  comments, descriptions and the statement's name.
- **This history.** `41a2439` adds the proof, and `59cee89` changes only the workflow and the
  verifier. The next four commits change certificate formats and checkers: integer arithmetic,
  fewer G3 certificates, kernel-reduction forms and a shared side-cone axis bank. `71290e0` adds
  module headers to the preparation scripts, the axis-bank input and a manual Palomar preflight
  workflow; it changes no proof file. The Challenge, the Solution and the Comparator
  configurations are unchanged throughout.
- **Export checks.** The stock Lean and NanoDa checks of the Solution export and the
  strengthened-Challenge control run with `verify_below_exponent.py`.

Palomar allows 5.5 hours for setup, build, export and the mandatory checks together. The runs
below are local; the protected run within that budget is Palomar's and is not yet recorded here.

| Revision | Toolchain | Build | Stock Lean | NanoDa, 4 threads | Strengthened Challenge | Receipt |
|---|---|---|---|---|---|---|
| Rehearsal, 2026-11-23, before a 29-file repair | v4.36.0 | clean, 4,248 modules, 1 h 44 min 12 s | finished in 9 h 26 min 27 s | overflowed | not recorded | development log |
| `84a09b7`, export `5e18a176` | v4.36.0 | not recorded | accepted, 6 h 29 min 44 s | accepted, 2 h 50 min 30 s; under x86-64 Linux translation, 4 h 48 min 43 s | not recorded | development receipts, 2026-11-24/25 |
| `fcf50cd`, export `9aae72d8` | v4.36.0 | clean, 4,235 modules, 1 h 8 min 51 s | accepted, 7 h 43 min 51 s, alongside NanoDa | accepted, 2 h 46 min 44 s | rejected at the named theorem, as required | development record, 2026-11-26 |
| `e3b1ab6` | v4.37.0-rc1 | clean, 4,235 modules, 37 min (2,220 s), 2026-11-26 | not run | not run | not run | development build log |
| `41a2439` and `59cee89`, export `ffeff558` | v4.37.0-rc1 | clean, 2026-11-26, with the three boundary audits, certificate regeneration and both side samples, as recorded in `41a2439`; a clean build of `59cee89` took 38 min 26 s, 2026-11-28 | accepted on `59cee89`, after NanoDa | accepted on `59cee89` | rejected at the named theorem, as required, 32 s | `verify_below_exponent.py --local` on `59cee89`, 2026-11-28: both kernels in 8 h 9 min 19 s, 8 h 11 min 45 s in all, peak memory 15.4 GB; `backtoback-20261127.log`, SHA-256 `ad9ed4ec` |
| `2aa5c4a` | v4.37.0-rc1 | incremental, about 2,600 modules rebuilt, 28 min, 2026-11-27, with the three boundary audits and `check.py` | not run | not run | not run | `snapshot2.log`, SHA-256 `e2996005` |
| `85696eb` | v4.37.0-rc1 | incremental, about 1,250 modules rebuilt, 6 min, with the same checks | not run | not run | not run | `snapshot3.log`, SHA-256 `1775a842` |
| `c7c7f50` | v4.37.0-rc1 | incremental, about 3,700 modules rebuilt, 16 min, with the same checks | not run | not run | not run | `snapshot4.log`, SHA-256 `5c7ee36c` |
| `e0d5919` | v4.37.0-rc1 | not recorded separately; its tree equals development revision `5cab174` | not run | not run | not run | not recorded |
| `71290e0`, export `ec6dbaad` | v4.37.0-rc1 | clean, 16 min 48 s, 2026-11-27; the three boundary audits, `check.py` and Palomar's file rules pass, and both side samples and the axis bank regenerate byte for byte | accepted, about 1 h 30 min, after NanoDa | accepted, about 22 min | rejected at the named theorem, as required, 31 s | `verify_below_exponent.py --local`, 2026-11-27: both kernels in 1 h 52 min 11 s, 1 h 54 min 18 s in all, peak memory 13.9 GB; a second run the same day: both kernels in 1 h 47 min 43 s, 1 h 50 min 0 s in all, peak memory 13.8 GB, `backtoback-20261127.log`, SHA-256 `ad9ed4ec` |

CI builds the whole repository on GitHub's standard runner in seven jobs:
one for the library, the statements and the smaller certificate groups,
five for the largest certificate groups side by side, and a final job
that builds the Solutions and runs the three boundary audits. The
workflow is started by hand, since a full run takes about 13 runner-hours.
[Workflow](.github/workflows/build.yml)

A second workflow, also started by hand, runs Palomar's own preflight
pipeline for the third result, pinned to one PalomarSubmission commit. Its
report is advisory and is not a submission.
[Preflight workflow](.github/workflows/palomar-preflight.yml)

## License

Apache-2.0.
