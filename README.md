# Dimension-independent Hlawka constants for Schatten norms

[![Palomar entry PALOMAR-2026-09-07-000005 (existence)](https://img.shields.io/badge/Palomar_%C2%B7_existence-PALOMAR--2026--09--07--000005-0b7285)](https://palomar-registry.org/entry?id=PALOMAR-2026-09-07-000005&version=1)
[![Palomar entry PALOMAR-2026-09-25-000006 (construction)](https://img.shields.io/badge/Palomar_%C2%B7_construction-PALOMAR--2026--09--25--000006-0b7285)](https://palomar-registry.org/entry?id=PALOMAR-2026-09-25-000006&version=1)
[![Palomar entry PALOMAR-2026-11-29-000084 (below exponent)](https://img.shields.io/badge/Palomar_%C2%B7_below_exponent-PALOMAR--2026--11--29--000084-0b7285)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000084&version=1)

This project formalizes four results on Hlawka's inequality in Lean 4
against Mathlib. The deficit of a sum is the sum of the norms minus the norm
of the sum. A Hlawka constant C bounds the deficit of x + y + z by C times the
sum of the deficits of x + y, x + z and y + z, for every triple; C = 1 is
Hlawka's classical inequality.

1. **Existence** (complex matrices, 1 ≤ p ≤ ∞). For 1 < p < ∞ a finite Hlawka
   constant exists that does not depend on the dimension; at p = 1 (2 × 2
   matrices) and p = ∞ (3 × 3 matrices) none exists. *Palomar: PALOMAR-2026-09-07-000005*
2. **Construction** (complex diagonal matrices, p ≥ 256). An explicit cyclic
   maximum K_p works in every size and is the sharp constant for n × n matrices
   with n ≥ 3. *Palomar: PALOMAR-2026-09-25-000006*
3. **Below the critical exponent** (real diagonal matrices, 2 ≤ p ≤ p_W). Hlawka's
   inequality holds with constant one in every finite dimension, where the
   critical exponent is p_W = log 3 / log(3/2) ≈ 2.7095. Its Challenge states this
   for real ℓ_p vectors, the same norm. *Palomar: PALOMAR-2026-11-29-000084*
4. **Synthesis** (complex diagonal matrices and real ℓ_pⁿ, p ≥ 1). Joining results 2
   and 3 with a new proof above p_W: K_p works for complex diagonal matrices of every
   size, and for n ≥ 3 it is the sharp constant both for n × n complex diagonal
   matrices and for real ℓ_pⁿ. The library proves K_p = 1 on [1, p_W] and K_p > 1
   above p_W. *Palomar: TBD*

```text
p:               1     2     p_W ≈ 2.71        256       ∞
                 ├─────┼─────┼─────────────────┼─────────┤
1 Existence      ○──── finite, dimension-independent ────○   complex matrices
2 Construction                                 ├── K_p ──○   complex diagonal matrices, sharp if n ≥ 3
3 Below exponent       ├─ 1 ─┤                               real diagonal matrices
4 Synthesis      ├──── 1 ────┼─────────── K_p ───────────○   complex diagonal matrices, sharp if n ≥ 3
```
At p = 1 no finite constant works for all complex 2 × 2 matrices. For complex diagonal
matrices of every size, result 4 gives constant one, since the library proves K₁ = 1.

## Statements

Existence, in namespace `PalomarHlawkaSchatten`, stated in its
[Challenge](ExistenceChallenge.lean) and proved in its [Solution](ExistenceSolution.lean):

- `dimension_independent_hlawka_constant_for_schatten_norms`: for every real
  p > 1, there is a single Hlawka constant for the Schatten p-norm on linear
  maps between all finite-dimensional complex inner product spaces; there is
  none for the trace norm on 2 × 2 operators or the operator norm on 3 × 3
  matrices.

Construction, in namespace `PalomarHlawkaSchatten.ConstructionDiagonal`, stated in its
[Challenge](ConstructionDiagonalChallenge.lean) and proved in its
[Solution](ConstructionDiagonalSolution.lean):

- `diagonal_hlawka_bound`: for every real p ≥ 256 and every size n, K_p is a
  Hlawka constant for the Schatten p-norm on complex diagonal n × n matrices.
- `diagonal_hlawka_sharp`: for every real p ≥ 256 and every size n ≥ 3, every
  Hlawka constant for the Schatten p-norm on complex diagonal n × n matrices
  is at least K_p.
- `cyclic_maximum_attained`: for every real p ≥ 256, K_p is attained at some
  t ∈ [1/2, 2].

Below the critical exponent, in namespace `HlawkaSchatten.LpThreshold`, stated in its
[Challenge](ConstructionDiagonalBelowExponentChallenge.lean) and proved in its
[Solution](ConstructionDiagonalBelowExponentSolution.lean):

- `hlawka_holds_below_exponent`: for every real p in [2, p_W] and every
  dimension n, 1 is a Hlawka constant for real ℓ_pⁿ.

Synthesis, also in namespace `HlawkaSchatten.LpThreshold`, stated in its
[Challenge](ConstructionDiagonalSynthesisChallenge.lean) and proved in its
[Solution](ConstructionDiagonalSynthesisSolution.lean):

- `diagonal_hlawka_bound`: for every real p ≥ 1 and every size n, K_p is a
  Hlawka constant for the Schatten p-norm on complex diagonal n × n matrices.
- `diagonal_hlawka_sharp`: for every real p ≥ 1 and every size n ≥ 3, every
  Hlawka constant for the Schatten p-norm on complex diagonal n × n matrices
  is at least K_p.
- `cyclic_maximum_attained`: for every real p ≥ 1, K_p is attained at some
  t ∈ [1/2, 2].
- `real_hlawka_least`: for every real p ≥ 1 and every dimension n ≥ 3, the
  sharp constant for real ℓ_pⁿ is K_p: it is a Hlawka constant and no smaller
  constant is.

## Palomar

Palomar, a public registry of machine-checked Lean proofs, has registered three
of the four results.

| Result | Entry | Registered | Commit | Statements checked | Independent checkers |
|---|---|---|---|---|---|
| Existence | [PALOMAR-2026-09-07-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-09-07-000005&version=1), version 1 | 2026-09-07 | [`97c3363`](https://github.com/savarin/hlawka-schatten/tree/97c3363af2722dd6e94ce4d3ef749fab1efab6bf) | [1 theorem](https://github.com/savarin/hlawka-schatten/blob/97c3363af2722dd6e94ce4d3ef749fab1efab6bf/ExistenceChallenge.lean) | nanoda |
| Construction | [PALOMAR-2026-09-25-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-09-25-000006&version=1), version 1 | 2026-09-25 | [`1829591`](https://github.com/savarin/hlawka-schatten/tree/1829591140522193a81ae721330e4d775c81123e) | [3 theorems](https://github.com/savarin/hlawka-schatten/blob/1829591140522193a81ae721330e4d775c81123e/ConstructionDiagonalChallenge.lean) | nanoda, con-ron |
| Below the critical exponent | [PALOMAR-2026-11-29-000084](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000084&version=1), version 1 | 2026-11-29 | [`7016578d`](https://github.com/savarin/hlawka-schatten/tree/7016578d181944149ce1c9887e48ad83f77827a8) | [1 theorem](https://github.com/savarin/hlawka-schatten/blob/7016578d181944149ce1c9887e48ad83f77827a8/ConstructionDiagonalBelowExponentChallenge.lean) | nanoda |

For each entry, Palomar compiled the Challenge and built its Solution at the listed commit,
and checked that the Solution proves exactly its Challenge's statements, using only Lean's three
standard axioms, with Lean's kernel and the checkers in the table. Its AI review
matched each statement to its description, with no warnings. A registration
covers only that commit and is not review by a human expert.
[Registry details](VERIFICATION.md#palomar-records)

## Context

Hlawka's inequality (C = 1) holds in every inner product space, but for the
Schatten p-norm it fails in general. Audenaert and Kittaneh asked whether a
constant C_p, independent of dimension, rescues it
([arXiv:1201.5232](https://arxiv.org/abs/1201.5232), Section 8.2, Problem 7),
and noted that none exists at p = ∞.

**Existence** answers their question: a constant independent of dimension
exists for every 1 < p < ∞, and none exists at either endpoint. The
p = 1 obstruction uses two rank-one projectors and a negative multiple of a
third, in dimension two. Lean proves the known obstruction at p = ∞ with the
witness diag(−1, 1, 1), diag(1, −1, 1), diag(1, 1, −1). The proof gives a
constant without claiming it is optimal.

**Construction** identifies the smallest constant for complex diagonal matrices.
For complex n × n diagonal matrices with n ≥ 3 (equivalently, complex
ℓ_pⁿ) and every real p ≥ 256, it is K_p, the smallest C that works
for every cyclic triple (−t, 1, 1), (1, −t, 1), (1, 1, −t) with t ∈ [1/2, 2].
The t = 1 triple is the p = ∞ witness above. The library proves 939p/2000 < K_p ≤ p for
p ≥ 256, so K_p grows linearly in p, in line with the failure at p = ∞. The cutoff 256 comes from the proof and is not claimed to
be optimal.

**Below the critical exponent** proves constant one in real ℓ_pⁿ for
2 ≤ p ≤ p_W and every dimension n. This proves Lee's Conjecture 4.9 (p = p_W,
n = 3) and the other cases his [Table 1](https://arxiv.org/abs/2610.23785v1)
lists as open (2 < p ≤ p_W, n ≥ 3), and answers
[Marinescu and Niculescu's Problem 1](https://arxiv.org/abs/2407.03278) in the
negative for 2 < p ≤ p_W. A [Prove2Me mission](https://prove2.me/missions/Sharp_diagonal_Hlawka_constants%3A_lower_the_cutoff_to_2) asks for precisely this
constant-one theorem (its leaf A).

The range lies between two classical facts. Constant one holds for 1 ≤ p < 2,
through the isometric embedding of ℓ_p in L¹, and fails above p_W: for the triple (−1, 1, 1), (1, −1, 1), (1, 1, −1), each vector and
the sum have norm 3^(1/p) and each pair sum has norm 2, so constant one needs
6 ≤ 4 · 3^(1/p), that is, p ≤ p_W.
[Witsenhausen](https://doi.org/10.1090/S0002-9939-1973-0390916-0) records this
example, crediting D. M. and M. F. Smiley; zero-padding extends it to every
n ≥ 3 (Lee, Corollary 3.10). For n ≥ 3 the failure also follows from the next
result's least-constant theorem and the library's lemma that K_p > 1 above p_W.

**Synthesis** extends the construction's sharp constant K_p from p ≥ 256 to every p ≥ 1:
for complex n × n diagonal matrices K_p works in every size, and nothing smaller works once
n ≥ 3. Real vectors already need the whole constant: for real ℓ_pⁿ with n ≥ 3 the least
constant is the same K_p. The library proves K_p = 1 on [1, p_W] and K_p > 1 above p_W, so in
dimension at least three constant one works exactly through p_W. The real statement at n = 3
also answers the same mission's other question (leaf B): whether K_p is a Hlawka constant in
real dimension three for p_W ≤ p ≤ 4.

For 1 < p < ∞ and n ≥ 3, any Hlawka constant for the Schatten p-norm on all complex n × n
matrices must therefore be at least K_p, by restriction to diagonal matrices; this
consequence is not stated separately in Lean. This repository does not determine the sharp
constant for general operators.

## How the proofs work

**Existence** moves the problem to Hilbert–Schmidt space, where Hlawka's
inequality holds with constant one, and pays a constant factor for the move. A
radial Mazur map sends each operator to a Hilbert–Schmidt vector of the same
norm. The original triple deficit is at most 2M_p times the images' triple
deficit, and each original pair deficit is at least 2m_p times the images'; so
Hlawka's inequality for the images gives the constant M_p/m_p. The two factors come from one scalar comparison: the ratio
of the Bregman divergence of |t|^p/p to the squared distance between scalar
Mazur images extends continuously and positively to the compactified real line,
so compactness bounds it between m_p and M_p. Spectral overlap weights lift the
comparison to Hermitian operators, and Hermitian dilation to rectangular ones.
The proof uses the convexity of |t|^p directly, not the
[Ball–Carlen–Lieb](https://doi.org/10.1007/BF01231769) theorems that motivated
it.

**Construction** shows that the worst triple is a cyclic one, so K_p, the
smallest C that works for every cyclic triple, works for every triple. The proof
first treats real vectors and argues by contradiction. A real counterexample
reduces to three coordinates. After relabeling and normalizing, a signed
permutation of the coordinates and a rescaling put it in a small box around the
t = 1 cyclic triple, where K_p
times the pair-deficit sum minus the triple deficit is convex; this convexity,
and the bounds that confine the triple, are where p ≥ 256 is used. Averaging
over simultaneous permutations of the vectors and their coordinates then gives a
positive multiple of a cyclic triple, which satisfies the bound by the
definition of K_p. Triples of unequal norms are included. Averaging over the
circle passes from real to complex entries. For a diagonal matrix D, evaluating
the trace of (D*D)^(p/2) in the coordinate basis gives the sum of the p-th powers
of the absolute values of its entries, so its Schatten norm is the coordinate
norm. Compactness of [1/2, 2] gives a maximizing cyclic triple. Padded with zeros
in larger dimensions, it shows that no smaller constant works.

**Below the critical exponent** proves the endpoint p = p_W first, then averages
down to every p between 2 and p_W. At p_W,
[Lee's four-ball criterion](https://arxiv.org/html/2610.23785v1#S4.Thmtheorem10)
reduces the inequality for x, y, z and −(x + y + z) to finding a common point of four
closed unit balls in the dual space ℓ_q, with q = log₂ 3, whose centres are built from dual
vectors that attain the norms of the three pair sums.
[Klee's intersection lemma](https://doi.org/10.4153/CJM-1951-031-2) reduces that
to covering a weight simplex by four convex sets, every three of which share a
vertex, and symmetry leaves one ordered
chamber of the simplex. Lean proves that eleven overlapping regions cover the part
of the chamber where all four weights are positive. On each, a scalar inequality
is proved by exact certificates that Lean's kernel checks, in integer and dyadic
arithmetic with real powers enclosed by rational bounds, together with analytic
estimates near the center of the simplex, near the edge where the two smallest
weights vanish and where the largest weight approaches one. Summing the scalar
inequality over the coordinates gives the required cover in every finite
dimension; separate arguments
handle zero weights, where the margins vanish. In two regions, convexity carries bounds
proved at the ends of a range across the whole range.

For 2 < p < p_W, independent positive stable variables express the ℓ_p norm as
a scaled average of ℓ_{p_W} norms, so the endpoint inequality passes to p by
averaging. [Lee](https://arxiv.org/html/2610.23785v1#S4.Thmtheorem6) uses this
argument in dimension three (Theorem 4.6 and Corollary 4.7), and
[Molchanov and Nagel](https://arxiv.org/abs/1806.08036) (Theorem 4.12, with Lemma
4.9) show that such representations exist in general. The Lean proof constructs
the stable laws and carries out the averaging in every finite dimension from two up;
dimensions 0 and 1 are handled directly. In this proof the Euclidean case p = 2 is proved separately, by averaging over Gaussian
projections.

**Synthesis** proves the real bound in every finite dimension first, in two ranges, then
carries it to complex diagonal matrices. Most of its certificate modules come from result 3: of
the 3,127 modules it imports that contain `decide +kernel`, 2,883 are shared with result 3. For
1 ≤ p ≤ p_W, one works in every finite dimension. The third result gives the bound at p_W, and the same
stable-law argument carries it down to every 1 < p < p_W, including p = 2. At p = 1 the ℓ₁ norm
is a sum of absolute values, so summing the one-dimensional inequality over the
coordinates gives the bound.

For 1 < p ≤ p_W this bound, applied to the cyclic triples, keeps the cyclic ratio
(triple deficit divided by the sum of the pair deficits) at most 1, and it equals
1 at t = 2. At p = 1 the ratio is 1/2 on [1/2, 1] and t/2 on [1, 2]. Hence
K_p = 1 throughout the lower range.

Above p_W the proof shows again that the worst triple is a cyclic one, now in
real coordinates. Over triples in ℝ³ with positive triple deficit, consider the
ratio of the pair-deficit sum to the triple deficit. A cyclic triple puts its
infimum at most 1/K_p. The proof shows that this infimum is attained, then
compares a minimizing triple with a stationary cyclic triple to obtain the
reverse inequality. The three-coordinate reduction then gives the inequality in every finite
dimension. In
dimension three and up, the triple (x, −x, 0) with x ≠ 0 shows that no constant
below 1 works, and the cyclic triples show that none below K_p does.

For p_W < p ≤ 17/4 the comparison rests on exact certificates: polynomial signs
certified through Bernstein coefficients, and 35 polyhedra in the space of the three
norms of the normalized minimizing triple, used to rule out impossible
configurations. One generic lemma shows that each
polyhedron lies in the hull of its listed corners, using Mathlib's Krein–Milman
theorem and an integer corner check that Lean's kernel decides. For p ≥ 17/4 a
curvature argument also proves the comparison.

The complex statements reuse the construction's averaging. Rotate the three complex
diagonals by a common angle and keep their real parts. For each of the seven vectors in the
inequality (the three diagonals, their pair sums and their total), average the p-th power
of the projected norm over all angles: the result is the p-th power of the complex norm times
one constant, the same for all seven. For any finite set of angles with nonnegative weights
summing to one, stack the projections at those angles, each scaled by the p-th root of its weight. The
seven norms of this longer real triple are the p-th roots of the seven weighted averages, so
the real bound, which holds in every dimension, holds for them. The circle average lies in
the closed convex hull of these finite weighted averages, and continuity carries the bound
to it. Each root is the corresponding complex norm times the same positive factor, which
cancels, so K_p works for complex diagonal matrices. The lower bound uses real triples, which are complex triples as well: the cyclic
triples for p > 1 and (x, −x, 0) with x ≠ 0 at p = 1.

The [blueprint](BLUEPRINT.md) gives all four arguments and maps their main steps to Lean modules.

## Novelty and audience

For existence and the construction, a search of the
[Marinescu–Niculescu survey](https://arxiv.org/abs/2407.03278),
[Audenaert–Kittaneh](https://arxiv.org/abs/1201.5232) and its forward citations
through September 2026 found no prior proof. Below
the critical exponent, a search on 21 November 2026 found no resolution of Lee's
Conjecture 4.9. Constant one is classical for 1 ≤ p ≤ 2, through the L¹ embedding,
so the novelty question starts above 2. Result 3 supplies the real upper bound from 2
through p_W. The 14 December 2026 search found no prior proof of the full real result
above p_W. No search covered
other proof assistants. The proofs have not been examined in depth by human
experts, and the novelty of their ideas has not been established.

The author directed the project. AI agents took part in developing, reviewing
and formalizing all four results; [formalization.yaml](formalization.yaml)
lists the models and describes their roles.

The audience is researchers in operator inequalities, noncommutative L_p
geometry, real ℓ_p geometry, and the formalization community working on
functional analysis in Lean/Mathlib.

## Trust boundary

Each result has a Mathlib-only Challenge, 29–54 lines of Lean not counting
comments or blank lines, and a Solution that proves it from the sorry-free
library under `HlawkaSchatten/`. To check a statement, read its Challenge;
Comparator checks that the Solution proves exactly that statement. No Solution
imports a Challenge, only the Challenge theorems contain `sorry`, and the only
axioms are `propext`, `Classical.choice` and `Quot.sound`. The proofs below and
above the critical exponent rest on generated certificates that Lean's kernel
decides with `decide +kernel` (written out in 2,883 below-exponent and 244
above-exponent modules of the default build, and run through a replay tactic in 48 more);
no proof uses `native_decide`,
`Lean.ofReduceBool` or an added axiom. [Details](VERIFICATION.md#trust-details)

## Build

The project pins Lean v4.37.0-rc1 and Mathlib `31ce06ea`. These commands build
the default targets and audit each Challenge and the axioms of its Solution:

```bash
lake exe cache get
lake build
uv run python scripts/check_boundary.py comparator-existence.json
uv run python scripts/check_boundary.py comparator-construction-diagonal.json
uv run python scripts/check_boundary.py comparator-construction-diagonal-below-exponent.json
uv run python scripts/check_boundary.py comparator-construction-diagonal-synthesis.json
```

These commands do not compare statements. Comparator runs, the negative controls (each
alters one statement, and Comparator must reject the mismatch), build times and summaries
of the local checks are in [VERIFICATION.md](VERIFICATION.md); result 4's four controls
were run outside this repository.

## License

Apache-2.0.
