# Dimension-independent Hlawka constants for Schatten norms

## Target

Prove that for every Schatten exponent p > 1, there exists a finite
constant C_p such that for all linear maps X, Y, Z between finite-dimensional
complex inner product spaces of any dimension,

    N(X) + N(Y) + N(Z) - N(X+Y+Z) ≤ C_p [N(X)+N(Y)-N(X+Y) + N(X)+N(Z)-N(X+Z) + N(Y)+N(Z)-N(Y+Z)]

where N is the Schatten p-norm. Prove that no such constant exists at the
trace norm (p = 1, 2 × 2 operators) or the operator norm (p = ∞,
3 × 3 matrices).
[Formal statement](ExistenceChallenge.lean)

For every real p ≥ 256, determine the sharp constant for complex diagonal
Schatten norms. The cyclic family is the triple (−t, 1, 1), (1, −t, 1),
(1, 1, −t) for t > 0. Its singleton norms are A_p(t) = (t^p + 2)^(1/p),
its pair-sum norms are B_p(t) = (2 |1-t|^p + 2^p)^(1/p), and its total
norm is 3^(1/p) |2-t|, so its ratio of triple deficit to pair-deficit sum is

    R_p(t) = (3 A_p(t) - 3^(1/p) |2-t|) / (6 A_p(t) - 3 B_p(t)).

The constant K_p is the maximum of R_p over t ∈ [1/2, 2]. Prove that K_p
is admissible in every finite dimension and sharp in each dimension at
least three.
[Formal statement](ConstructionDiagonalChallenge.lean)

The third target is Hlawka's inequality with constant one on real
coordinates. For 2 ≤ p ≤ p_W = log(3)/log(3/2) and every n ≥ 0, the
triple deficit in ℝⁿ with the ℓ_p norm is at most the sum of the
three pair deficits. For contrast, in dimension three the triple (−1, 1, 1),
(1, −1, 1), (1, 1, −1) breaks the bound for p > p_W; Witsenhausen
credits this counterexample to D. M. and M. F. Smiley. Its pair sums have norm
2, and the remaining four vectors have norm 3^(1/p).
[Formal statement](ConstructionDiagonalBelowExponentChallenge.lean) ·
[Witsenhausen, Proposition 2](https://doi.org/10.1090/S0002-9939-1973-0390916-0)

The fourth target widens the second to every p ≥ 1 and adds the real case:

- For every real p ≥ 1 and n ≥ 0, prove that K_p is a Hlawka constant for the Schatten
  p-norm on complex diagonal n × n matrices (`diagonal_hlawka_bound`).
- For every real p ≥ 1 and n ≥ 3, prove that no smaller constant works there
  (`diagonal_hlawka_sharp`).
- For every real p ≥ 1, prove that some t ∈ [1/2, 2] attains K_p (`cyclic_maximum_attained`).
- For every real p ≥ 1 and n ≥ 3, prove that K_p is the least Hlawka constant for real ℓ_pⁿ
  (`real_hlawka_least`).

All four theorems are in `HlawkaSchatten.LpThreshold`. The first three are the second
target's statements with 256 ≤ p weakened to 1 ≤ p.
[Formal statement](ConstructionDiagonalSynthesisChallenge.lean)

## Proof route

### Interior existence and endpoints

**Scalar comparison.** Put φ(t) = |t|^p/p, β_p(a,b) = φ(a) − φ(b) − φ′(b)(a − b) and
ψ_p(t) = sgn(t)|t|^(p/2). For b ≠ 0 and a ≠ b, divide β_p(a,b) by |ψ_p(a) − ψ_p(b)|². Both
scale by |b|^p, so the ratio depends only on t = a/b. Its limit at 1 is 2(p − 1)/p². At
either end of the line it tends to 1/p, also the ratio for b = 0 and a ≠ 0. The resulting
positive continuous function on the one-point compactification of ℝ has bounds
0 < m_p ≤ M_p. Thus for all a and b,

    m_p |ψ_p(a) - ψ_p(b)|² ≤ β_p(a,b) ≤ M_p |ψ_p(a) - ψ_p(b)|².

**Spectral lift.** For two Hermitian operators with eigenbases {e_i}, {f_j},
the Bregman and squared-Mazur quantities decompose as double sums weighted
by |⟨e_i, f_j⟩|². These weights are nonnegative with rows and columns summing
to one, so the scalar two-sided estimate lifts without changing m_p, M_p.

**Hermitian dilation.** Every rectangular operator T embeds as the
off-diagonal block of a Hermitian operator whose Schatten p-norm is
2^{1/p} ‖T‖_p. The odd functional calculus extracts the rectangular
Mazur map, while the even functional calculus identifies its Schatten-2
power with the original Schatten-p power. The squared Mazur distance doubles under
dilation. The comparison uses half the dilated Bregman trace.

**Variational comparison.** Normalize each nonzero input Xᵢ to the Schatten p-unit sphere
and give it weight N(Xᵢ). Minimize the weighted Bregman sum over a common point of that
sphere: its minimum is the original deficit. The corresponding minimum of the weighted
squared distances on the Hilbert–Schmidt unit sphere is twice the deficit of the mapped
inputs.

**Radial Mazur map.** Restore each weight as the length of its image, so each operator goes
to a Hilbert vector of the same norm. The original triple deficit is at most 2M_p times the
mapped one, and each pair deficit is at least 2m_p times the mapped one; zero inputs give
the lower-arity cases directly. Hilbert Hlawka on the images gives M_p/m_p.

**Trace norm endpoint (p = 1).** For c, s ≥ 0 with c² + s² = 1 and s² ≤ 1/2, take
the projectors onto (c, s) and (c, −s), and −2s² times the projector onto (0, 1).
This triple has triple deficit 4s² and pair-deficit sum at most 8s⁴; for any proposed C, s² = 1/(16(|C| + 1)) gives 8|C|s⁴ < 4s², a contradiction. The
calculation uses the exact 2D identity ‖T‖₁² = ‖T‖₂² + 2 normDet(T).

**Operator norm endpoint (p = ∞).** Take the cyclic triple at t = 1 as three diagonal
matrices. Each has norm one, each pair sum has norm two and the total has norm one, so the
pair deficits vanish while the triple deficit is two.

### Sharp diagonal constant (p ≥ 256)

The first route shows that some constant works, not which is smallest. For
complex diagonal matrices of size at least three, the smallest is K_p, and the operator-norm witness
above is the t = 1 member of the cyclic family that defines it: after
normalization, a strict counterexample would have to lie near that triple.
This route shares three inputs with the first — the gap definitions, the
convexity of |t|^p and the spectral trace identity for diagonal operators —
and does not use the existence theorem.

**Three-coordinate reduction.** First work over ℝ, with S the sum of the three norms, T
the norm of the total and P the sum of the three pair-sum norms; the goal is
(2K_p − 1)S + T ≥ K_p P. Fix the three pair power sums, which fixes P, and vary
nonnegative coordinate weights. The left side is concave in those weights; a compact minimization produces a minimizer
supported on at most three coordinates.

**Scalar confinement.** The four vectors x, y, z, -(x+y+z) form a
zero-sum quadruple; relabeling it preserves the multiset of the three pair-sum norms,
since complementary pairs have opposite sums. Relabel so that the total norm is largest,
then normalize the three singleton norms to sum to one. Weighted scalar convexity shows
that a strict failure forces K_p < f_p(T), where

    f_p(q) = (1 - q) / (2 (1 - ((1 + q^p) / 2)^{1/p}))

The cyclic witness t = p^{-1/p} and a separate estimate at q₀ = 53/150 give

    f_p(q₀) < (939/2000) p < K_p,     p ≥ 256

Since f_p is nonincreasing on [0, 1), this forces T < q₀. The sum of the pair deficits is
then less than 2/p.

**Coordinate localization.** Each nearly saturated pair chooses a
coordinate where, after a common sign choice, both entries are within 14/(5p) of their
vectors' norms; two pairs cannot share one without violating the total-norm
bound. After reorientation and rescaling by three, the triple lies in a radius-19/100 entrywise
box around J − 2I (the t = 1 member of the cyclic family).

**Curvature and averaging.** The Hessian coefficients

    b_p = (p-1) (43/100)^{p-2} / (3 (157/100)^{p-1})
    d_p = 2 (p-1) (38/100)^{p-2} / (162/100)^{p-1}

satisfy 1200 p d_p < b_p for p ≥ 256, making the sharp deficit convex
throughout the box. Averaging over simultaneous permutations of the three vectors and their coordinates makes
all diagonal entries equal and all off-diagonal entries equal. The off-diagonal entry lies in
[0.81, 1.19] and the diagonal one in [−1.19, −0.81], so dividing by the off-diagonal entry
gives a cyclic triple with 1/2 ≤ t ≤ 2. Convexity preserves a strict failure in this average,
contradicting the definition of K_p.

**Complex and diagonal transfer.** The real bound applies to the p-th roots of the seven
circle-averaged powers, as detailed under "Complex diagonal matrices" below. The
singular-value power sum of a diagonal matrix equals the coordinate power sum, giving the
Schatten norm after taking the root.

**Sharpness and attainment.** The cyclic vectors embed into every
dimension at least three. Their ratio is continuous on [1/2, 2] and
attains a maximum by compactness; no closed formula for the maximizing
parameter is asserted.

### Constant one below the critical exponent

**Splitting the exponent range.** At p = 2, averaging the scalar
Hlawka inequality over Gaussian projections gives every finite
dimension. The argument below proves p_W, then transfers it to
2 < p < p_W. The interior-exponent proof handles dimensions 0 and
1 directly.
[Euclidean case](HlawkaSchatten/BelowExponent/Euclidean.lean) · [Assembly](HlawkaSchatten/BelowExponent/Assembly.lean)

The mathematical assembly is:

```text
Eleven profile regions, with bounds for every row direction
                          |
             Symmetry and exact face certificates
                          |
           Row inequality on the whole weight simplex
                          |
             Four dual balls and Klee's lemma
                          |
         Hlawka at p_W in every finite dimension
                          |
       Stable-law averaging and the Euclidean case
                          |
                     2 ≤ p ≤ p_W
```

**The endpoint as a row inequality.** At p_W the dual exponent is
q = log₂ 3, so 2^q = 3. Write x₀ = x, x₁ = y, x₂ = z and
x₃ = −(x + y + z). The inequality bounds the sum of the three pair
norms by Σ_s ‖x_s‖. Use the sign rows (+++), (−−+), (−+−)
and (+−−). Write ε_j(s) for the j-th sign of row s. Let r_j(s) be the other row
with the same j-th sign as s.
For weights t in the simplex Δ ⊂ ℝ⁴ and v ∈ ℝ³, put

    g_s(t, v) = Σ_j ε_j(s) (t_s + t_{r_j(s)}) v_j.

The row inequality (R_t) asks for π ∈ Δ and γ ∈ ℝ³, with γ ≥ 0 and
Σ_j γ_j ≤ 1, such that

    Σ_s π_s |g_s(t, v)|^q ≤ Σ_j γ_j |v_j|^q   for every v ∈ ℝ³.

The vectors x₀ + x_{r_j(0)} are −(y + z), x + z and x + y, in that order.
Take corresponding norming vectors u_j in the ℓ_q unit ball and put c_s = ½ Σ_j ε_j(s) u_j. A common point w of the four
unit balls centered at c_s gives the desired bound by Hölder's
inequality. The zero sum cancels w. Set P(t) = −Σ_r t_r c_r.
In coordinate i put v = (u₀(i), u₁(i), u₂(i)); then g_s(t, v) is coordinate i of
c_s − P(t). Summing (R_t) over i gives Σ_s π_s ‖c_s − P(t)‖_q^q ≤ Σ_j γ_j ‖u_j‖_q^q ≤ 1,
so at least one distance is at most one. Thus the four sets
C_s = {t ∈ Δ : ‖c_s − P(t)‖_q ≤ 1} cover Δ. They are compact and
convex. Two sign rows agree in one place, so the vertex e_r lies
in every C_s with s ≠ r. Klee's intersection lemma gives t in
all four sets, and w = P(t).
[Rows](HlawkaSchatten/BelowExponent/Defs.lean) · [Norming](HlawkaSchatten/BelowExponent/Norming.lean) ·
[Endpoint reduction](HlawkaSchatten/BelowExponent/Reduction.lean) ·
[Klee's lemma](HlawkaSchatten/BelowExponent/Intersection.lean) ·
[Lee's four-ball criterion, Theorem 4.10](https://arxiv.org/html/2610.23785v1#S4.Thmtheorem10)

**Profiles and row directions.** Call a weight vector t ∈ Δ a profile. The regions below
cover the ordered profiles with positive weights.
For each profile, the chosen weights π and γ must also work for every
row v. Scaling v by a nonzero real a multiplies both sides of (R_t)
by |a|^q. For a nonzero row, divide by a coordinate of maximal absolute
value: that coordinate becomes 1 and the other two lie in [−1, 1]. The zero row
satisfies (R_t) directly. The bulk certificate therefore uses three
square charts for the row directions; other regions use charts or
closed forms adapted to their equality cases. Applying the scalar
inequality coordinate by coordinate is what makes the endpoint
argument work in every finite dimension.
[Row normalization](HlawkaSchatten/BelowExponent/Interpolation.lean#L216) ·
[Summing coordinates](HlawkaSchatten/BelowExponent/Reduction.lean#L37)

**Ordered chamber.** Relabelling t permutes the three pairings and
can reverse their signs. It suffices to treat t₀ ≥ t₁ ≥ t₂ ≥ t₃ > 0.
At t₃ = 0 a point-mass certificate handles the closed boundary.
[Symmetry](HlawkaSchatten/BelowExponent/Symmetry.lean) · [Boundary](HlawkaSchatten/BelowExponent/Boundary.lean)

**An exact face certificate.** If t_s = 0, take π_s = 1, π_r = 0
for r ≠ s, and γ_j = t_{r_j(s)}. The partners enumerate the other
three profile coordinates, so γ_j ≥ 0 and Σ_j γ_j = 1. For q ≥ 1,
convexity of the absolute q-th power gives

    |g_s(t, v)|^q = |Σ_j γ_j ε_j(s) v_j|^q
                 ≤ Σ_j γ_j |v_j|^q.

This is (R_t) for every v. The construction covers each entire
closed face, including its edges and vertices.
[Point-mass certificate](HlawkaSchatten/BelowExponent/Boundary.lean#L35)

**Eleven regions.** Use depth ε = 1 − t₀, edge mass ℓ = t₂ + t₃,
τ = t₀/(t₀ + t₁), imbalance e = t₀ − t₁, σ = ℓ/ε,
facet coordinate f = t₂/(1 − t₃), and directions m = t₃/ε and
M = t₁/ε. For the corner put h = 1 − e and k = σ/(2 − σ).
The theorem `ordered_mem_region` covers the ordered chamber.
[Exact region predicates](HlawkaSchatten/BelowExponent/Coverage.lean)

| Region | Inequalities | Proof |
|---|---|---|
| Bulk | t₃ ≥ 1/500 | A 167-cell tangent cover outside the central cube and a covariance estimate inside |
| Facet interior | t₃ ≤ 1/500, f ≥ 1/20 | Adaptive row certificates on 116 prisms |
| Edge junction | ℓ ≤ 1/4000, 1/4 ≤ τ ≤ 3/4 | Balanced weights |
| Balanced edge | 1/4096 ≤ ℓ ≤ 74/4096, 0 ≤ e ≤ 1/2 | Balanced weights on 13 slabs |
| Facet strip | 1/64 ≤ f ≤ 1/20, 1/4 ≤ τ ≤ 3/4, t₃ ≤ 1/400, 8t₃ ≤ t₂ | Balanced edge up to ℓ = 74/4096, then four constant-weight runs checked at both ends |
| Deep facet | t₃ ≤ 1/500, f ≤ 1/20, ε ≥ 1/8, σ ≥ 1/5, τ ≥ 3/4 | Adaptive row certificates |
| Vertex middle | m ≥ 1/20, M ≤ 4/5, ε ≤ 1/20 | Bounds on the value, first derivative and second derivative, plus corner checks |
| Vertex band | 1/40 ≤ m ≤ 1/20, M ≤ 4/5, ε ≤ 1/12 | The same interval method as the middle region |
| Vertex side | m ≤ 1/40, M ≤ 4/5, ε ≤ 1/8 | Full outer checks and two near-cone layers, with witnesses interpolated in normalized depth |
| Vertex edge | σ ≤ 7/10000, ε ≤ 13/50 | Balanced weights |
| Vertex corner | 7/10000 ≤ σ ≤ 1/5, 0 < h ≤ 1/(2 − k) | Balanced weights in separate charts |

The central cube is maxₛ |tₛ − 1/4| ≤ 1/500. Within the bulk the tangent
proof covers the complement of the open cube, so both proofs include its boundary. [Bulk tangent cover](HlawkaSchatten/BelowExponent/Tangent/OutsideCube.lean#L23)

**Convexity across a range.** Two regions prove a bound at the ends of a range and let
convexity carry it across. On the facet strip the balanced edge covers ℓ ≤ 74/4096; beyond it
the slab weight is constant on four runs of knots, and at a fixed weight and imbalance a
nonnegative gap at both ends of a run gives a nonnegative gap throughout
(`balancedFacetGap_nonneg_lerp`). So 8 of the 160 knot files are imported, counting each
shared end at both weights. On the vertex side, fix the direction ρ = (t₃, t₂, t₁)/ε and write
η = ε/(1 − 2ε) for the normalized depth, 0 < η ≤ 1/6. For a test row z write
L = Σ_j (1 − ρ_j)z_j and J(a) = sgn(a)|a|^(q−1). The normalized row test
|Σz + 2ηL|^q ≤ Σ d_j |z_j|^q + q L Σ W_j J(z_j) is convex in η on the left and affine in the
witness rows (d, W) on the right, and L does not depend on η. So witnesses that pass at η = 0
and η = 1/6 pass at every η between once interpolated (`depthRowTest_lerp`). The
interpolated rows keep W − ηd ≥ 0, which `rowAt_of_normalized` needs. At depth zero the rows
give W₀ − ηd₀ ≥ 7/150. At T = 1/6, the checked weights give W_T ≥ 0, and W_T − Td_T is 4/3
times a nonnegative fifth root. Thus W_T − ηd_T ≥ 0 throughout the interval, and interpolating
the two rows gives W − ηd ≥ 0. Only the
near-cone grid is reduced, to its two end layers [0, 1/40] and [13/80, 1/6]: 102 of its 510
generated cells. The outer rows keep their full proof, applied at both ends. The other
generated files stay in the repository, outside the imports of results 3 and 4.
[Facet-strip runs](HlawkaSchatten/BelowExponent/FSlabRuns.lean) ·
[Depth interpolation](HlawkaSchatten/BelowExponent/Vertex/SideDepthInterpolation.lean) ·
[Side from two depths](HlawkaSchatten/BelowExponent/Vertex/SideCutCorners/DepthEndsComplete.lean)

**Balanced weights.** One family uses

    π = (μ(1 − e)/2, μ(1 + e)/2, (1 − μ)/2, (1 − μ)/2)
    γ = ((1 − μ(1 − ℓ))/2, (1 − μ(1 − ℓ))/2, μ(1 − ℓ)).

The row values have closed forms for every real q. The balanced edge
uses fixed μ values on 13 slabs. The vertex corner takes
μ = a · (3/5)(1 + h/16) σ^(12/25), with a = 1 when σ < 3/20
and a = 49/50 otherwise.
[Balanced weights](HlawkaSchatten/BelowExponent/Balanced.lean#L28) · [Edge schedule](HlawkaSchatten/BelowExponent/G1Far.lean#L32) ·
[Corner charts](HlawkaSchatten/BelowExponent/G3Wider.lean)

**From a certificate to a real inequality.** Lean checks the
certificate's exact integer or dyadic arithmetic with `decide +kernel`.
Soundness lemmas turn a passing check into a real inequality on a
closed box, and coverage lemmas join the boxes. Some checkers' arithmetic
uses kernel-oriented helpers, each proved equal to the readable operation
it replaces, so the soundness lemmas reason about the readable forms. The
rational bounds
1054/665 < log₂ 3 < 485/306 follow from 2^1054 < 3^665 and
3^306 < 2^485. Several charts use tighter local intervals.
[Exponent brackets](HlawkaSchatten/BelowExponent/Exponents.lean)

For the bulk, `rowAt_of_cellOK` assembles these steps. At each profile
vertex, the checker compares the convex row output with affine lower
bounds for the input powers on a rectangle where each varying row
coordinate has a fixed sign. Four corner comparisons therefore give
the inequality throughout the rectangle. The checked subdivision trees
cover all three closed square charts, including their shared split
lines, and homogeneity extends the result to every row v. Keeping the
same weights π and γ, convexity in t then extends the profile-vertex
bounds to the whole cell. A separate coverage theorem places every
ordered bulk profile outside the central cube in a certified cell;
the central cube has an analytic estimate.
[Cell soundness](HlawkaSchatten/BelowExponent/Tangent/CellRows.lean#L63) ·
[Closed rectangle coverage](HlawkaSchatten/BelowExponent/Tangent/Real.lean#L59) ·
[Bulk coverage](HlawkaSchatten/BelowExponent/Tangent/OutsideCube.lean#L23)

**Transfer by positive stable laws.** For n ≥ 2 and 2 < p < p_W let α = p/p_W
and take independent nonnegative Sᵢ with Laplace transform
E exp(−λSᵢ) = exp(−λ^α). For W = Σᵢ Sᵢ |xᵢ|^(p_W), independence gives
the Laplace transform exp(−λ^α ‖x‖ₚ^p), which is that of ‖x‖ₚ^(p_W) S₁. A fractional
moment formula applied to the transform gives E W^(1/p_W) = c_p ‖x‖ₚ, where
c_p = E S₁^(1/p_W) is positive and finite because 1/p_W < α. Since W^(1/p_W) is the
ℓ_{p_W} norm after multiplying coordinate i by Sᵢ^(1/p_W), this represents the norm as a
scaled average of ℓ_{p_W} norms; the same random scaling applies to all three vectors, and
c_p cancels. Both deficits are linear in the norm, so the
inequality passes to the average. For the law, the proof takes a
compact limit of the laws of exp(−S) on [0, 1], where S is a finite
Pareto sum. The limit gives zero mass to 0, so applying u ↦ −log u
gives the stable law. Result 3 handles dimensions zero and one directly in this range.
[Transfer](HlawkaSchatten/BelowExponent/Transfer.lean) · [Stable law](HlawkaSchatten/BelowExponent/StableLaw.lean) ·
[Fractional moment](HlawkaSchatten/BelowExponent/FractionalMoment.lean) ·
[Lee's dimension-three transfer](https://arxiv.org/html/2610.23785v1#S4.Thmtheorem6) ·
[Stable-law nesting, Molchanov–Nagel](https://arxiv.org/abs/1806.08036)

### Sharp constant for every p ≥ 1

**Up to the critical exponent.** The third result gives constant one at p_W in every finite
dimension. The moment estimate above needs only 1/p_W < p/p_W < 1. Thus the same averaging
works for every 1 < p < p_W, including p = 2. At p = 1, sum Hlawka's inequality on ℝ
(`hilbert_hlawka`) over the coordinates.

**Sharpness.** The lower bound needs only p > 0. In dimension n ≥ 3 take the first unit
vector x. For (x, −x, 0) the triple deficit and the sum of the pair deficits both equal 2.
Thus 2 ≤ 2C, so 1 is best on [1, p_W].

**The cyclic maximum.** For 1 < p ≤ p_W the bound in dimension three gives R_p(t) ≤ 1 on
[1/2, 2], with equality at t = 2. At p = 1 the numerator on this interval is 6t. The
denominator is 12t up to t = 1 and 12 thereafter. Thus R_1(t) is 1/2 on [1/2, 1] and t/2
on [1, 2]. Again the maximum is 1 at t = 2.
[FromCritical](HlawkaSchatten/AllExponents/FromCritical.lean) ·
[ConstantOne](HlawkaSchatten/AllExponents/ConstantOne.lean) ·
[BestConstant](HlawkaSchatten/AllExponents/BestConstant.lean)

**Above the critical exponent.** For p > p_W let λ be the infimum
of the ratio of the pair-deficit sum to the triple deficit over triples in ℝ³ with positive
triple deficit. The rough bound with constant p and a maximizing cyclic triple give
1/p ≤ λ ≤ 1/K_p < 1. Normalize the sum of the three norms to one. For ratios at most
(1 + λ)/2, a secant estimate keeps the norm of the total bounded away from one. The
resulting compact set contains a triple with ratio below the cutoff, so its minimum is the
global infimum λ (`Reduction/Attainment`).

The three-coordinate reduction carries the inequality "pair-deficit sum ≥ λ times triple
deficit" to every finite dimension (`Reduction/DimensionAdapter`). In particular one may
append a fourth coordinate to each vector, with entries s^(1/p) times an arbitrary row of
three real numbers. Differentiating the resulting inequality from the right at s = 0 gives
a constraint used to show that every input entry and every entry of the total is nonzero
(`Geometry/AllRow`, `Geometry/SharpNonzeroMembers`). Once λ = 1/K_p, the same reduction
gives the bound in all dimensions.

To prove the reverse inequality,
[FiniteRange](HlawkaSchatten/AboveExponent/FiniteRange.lean) treats (p_W, 16/5], [16/5, 17/5]
and [17/5, 17/4]. For p ≥ 17/4, `UpperRay.RayActualCloseV2` uses curvature estimates to
compare a minimizing triple with a cyclic triple attaining K_p.
[FullRange](HlawkaSchatten/AboveExponent/FullRange.lean) combines the bounds, including p_W.

For p_W < p ≤ 17/4, the comparison proceeds as follows. Paths are relative to
`HlawkaSchatten/AboveExponent/`.

1. Take a triple attaining λ and scale it so that ‖x + y + z‖ₚ = 1 (`Reduction/SharpData`).
   Choose signs and coordinates so that the off-diagonal part of each normalized pair sum
   has ℓ_p norm at most 17/25 (`Geometry/ActualPhysicalNormalization`). On [17/5, 17/4]
   this supplies the required bound of 7/10.
2. The certificates use two coordinates for p, distinct from the three proof ranges above:
   on [5419/2000, 3] write p = 5419/2000 + (581/2000)u, and on [3, 17/4] write
   p = 3 + (5/4)u, in each case with 0 ≤ u ≤ 1 (`Uniform/Adapters/ExponentCoordinates`).
3. Bound the variable powers and certify polynomial signs through Bernstein coefficients
   on the required intervals (`Uniform/Certificates`, `Uniform/Polynomial`).
4. On [17/5, 17/4] the second exponent coordinate satisfies u ≥ 8/25
   (`Uniform/Adapters/PhysicalReciprocalCuts`).
5. For any triple define its cost at μ as the pair-deficit sum minus μ times the triple
   deficit. Locate a root r of `scalarTrialPhi` by the intermediate value theorem. It gives
   0 < μ < 1 and t = 1 − 2r where the cyclic cost and its derivative in t both vanish
   (`Uniform/Trial/BracketedTrial`).
6. Normalize the cyclic triple to have total norm one, like the minimizing triple. In the
   minimizer’s cost at μ, replace each norm by its excess over its linear approximation at
   the corresponding cyclic vector. Call the result F, and interchange the triples, keeping
   μ fixed, to get G. Pair and projection estimates give F ≥ θG for a positive weight θ
   (`Uniform/Comparison/ActualEnergyCoupling`).
7. Stationarity expresses F − θG as (λ − μ) times a factor proved positive, so λ ≥ μ. The
   zero cyclic cost gives μ = 1/R_p(t) ≥ 1/K_p, so λ = μ = 1/K_p (`Comparison/Costs`,
   `Uniform/Adapters/RowReciprocalClose`).

To rule out impossible configurations of the normalized triple, the proof uses 35 polyhedra
in ℝ³, the space of its three norms (8 floor cells, 21 lower cells and 6 peak cells):
every point meeting a cell's linear guards is a convex combination of its listed vertices.
One generic lemma covers all 35
([Geometry.lean](HlawkaSchatten/AboveExponent/Checks/CornerHull/Geometry.lean), `cover_of_corners`):
a polyhedron in ℝ³ cut out by linear inequalities with integer coefficients, whose first six rows bound
each coordinate above and below, lies in the convex hull of any point list that passes the
corner check. Three independent tight rows fix each extreme point by Cramer's rule, so the
integer check forces it into the list. The hull of a finite list is closed. The box rows make
the polyhedron compact, so Mathlib's Krein–Milman theorem (`closure_convexHull_extremePoints`)
puts the whole polyhedron in that hull.
Per cell the kernel runs `cornerCheck` (`Checks/CornerHull/IntegerCheck.lean`, `decide +kernel`):
every triple of rows is singular, meets at a point outside some row, or meets at a listed point.
Every cell's first six guards are its box, so the lemma applies to all 35 cells (7 to 13 rows,
6 to 12 vertices, 7,536 row triples in all). Each cell’s `hull` theorem gives convex weights in the order of the listed vertices
(`Checks/Main{Floor,Low,Peak}Hulls/CellNNN`).

**Complex diagonal matrices.** The real bound, now proved for every p ≥ 1 in every dimension,
transfers to complex coordinates by the construction's circle averaging, which needs only
p > 0 besides the real bound. Rotate x, y and z by the same angle and take real parts.
Record the p-th powers of the norms of the three projections, their pair sums and their
total (`sevenProjections` in `DiagonalConstruction.ComplexTransfer`). To realize a finite
convex combination of these lists, concatenate the real projections scaled by the p-th roots
of their weights, and apply the real inequality to the resulting triple. The circle average
lies in the closed convex hull, so continuity gives the inequality for the p-th roots of its
entries. These are the complex norms times the common positive factor
`(circleMoment p) ^ (1 / p)`, which cancels. The
Schatten norm of a diagonal matrix is the ℓ_p norm of its diagonal
(`diagonalSchattenNorm_eq_lpNorm`). Sharpness uses the construction's cyclic lower bound for
p > 1 and the real triple (x, −x, 0) with x ≠ 0 at p = 1; attainment uses the construction's lemma for
p > 1 and t = 2 at p = 1. The real least constant is written K_p, because K_p ≥ 1 for p ≥ 1
(`one_le_cyclicConstant_of_one_le`).
[ComplexDiagonal](HlawkaSchatten/AllExponents/ComplexDiagonal.lean)

## Key lemmas

### Interior existence and endpoints

- Compactness gives the extended scalar ratio a positive lower bound m_p and a finite
  maximum M_p.
- The spectral overlap weights are nonnegative and sum to one along rows and columns. The
  trace expansions use these weights, so summing the scalar inequalities gives the
  Hermitian comparison.
- Hermitian dilation scales Schatten norms by 2^{1/p}; the squared Mazur distance scales by 2. The odd functional calculus preserves the
  off-diagonal block structure.
- The Hilbert Hlawka inequality (triple deficit ≤ sum of pair deficits in
  inner product spaces) is the final comparison tool.
- For a two-dimensional domain, ‖T‖₁² = ‖T‖₂² + 2 normDet(T), where normDet(T)
  is the product of the two singular values.

### Sharp diagonal constant (p ≥ 256)

- The sparse minimizer of the concave objective has support at most three,
  proved by a second maximization over squared weights.
- The scalar separation f_p(q₀) < (939/2000) p < K_p and K_p ≥ 1 confine a
  strict counterexample; the rough bound K_p ≤ p enters the convexity estimate.
- The cyclic witness t = p^{-1/p} gives a lower bound forcing total norm
  below 53/150.
- Distinct pair-maximizing coordinates: two saturated pairs cannot share a
  coordinate without violating the total-norm bound.
- The curvature margin 1200 p d_p < b_p makes the complete deficit
  Hessian nonnegative on the box for every real p ≥ 256.
- The circle-projection hull transfer: stacking projections proves the bound for the p-th
  roots of finite convex combinations of the seven powers, and continuity extends it to the
  closed convex hull, which contains their circle average.
- The diagonal singular-value identity: a diagonal operator's
  singular-value power sum equals its coordinate power sum.

### Constant one below the critical exponent

- A common point of the four dual unit balls gives the desired endpoint
  bound by Hölder's inequality and the zero sum of the four primal
  vectors. [Norming](HlawkaSchatten/BelowExponent/Norming.lean)
- The row estimate covers the weight simplex by four compact convex
  sets. Each three share a simplex vertex. Klee's intersection lemma
  supplies a point in all four sets. [Reduction](HlawkaSchatten/BelowExponent/Reduction.lean) ·
  [Klee's lemma](HlawkaSchatten/BelowExponent/Intersection.lean)
- The integer comparisons 2^1054 < 3^665 and 3^306 < 2^485 give the
  interval 1054/665 < log₂ 3 < 485/306 used to enclose real powers.
  [Exponent brackets](HlawkaSchatten/BelowExponent/Exponents.lean)
- Relabelling and the zero-weight certificate extend the result on
  the ordered chamber to the closed simplex. [Symmetry](HlawkaSchatten/BelowExponent/Symmetry.lean) ·
  [Boundary](HlawkaSchatten/BelowExponent/Boundary.lean)
- At a fixed weight μ and imbalance, nonnegativity of the balanced facet gap at both ends of
  a length interval gives it throughout (`balancedFacetGap_nonneg_lerp`, no width bound). On
  the vertex side, `depthRowTest_lerp` interpolates the witnesses between normalized depths 0
  and 1/6, and `rowAt_of_depth_ends` uses the endpoint tests and weight signs to prove the
  side bound. [Facet-strip runs](HlawkaSchatten/BelowExponent/FSlabRuns.lean) ·
  [Depth interpolation](HlawkaSchatten/BelowExponent/Vertex/SideDepthInterpolation.lean)
- For 2 < p < p_W and W = Σᵢ Sᵢ |xᵢ|^(p_W), the fractional moment
  satisfies E W^(1/p_W) = c_p ‖x‖ₚ with c_p > 0. Integrating the
  endpoint inequality gives constant one at p.
  [Stable moments](HlawkaSchatten/BelowExponent/StableMoments.lean) · [Transfer](HlawkaSchatten/BelowExponent/Transfer.lean)

### Sharp constant for every p ≥ 1

- For p > p_W, `sharpReciprocal_attained` gives a minimizer. In the finite range
  `sharpTriple_comparison_close` turns the two cost estimates and positivity into μ ≤ λ. On
  the upper ray the comparison uses a maximizer of the cyclic ratio.
- `cover_of_corners`: a polyhedron in ℝ³ defined by linear inequalities with integer
  coefficients, the first six giving lower and upper bounds for x, y and z, lies in the
  convex hull of any point list that passes `cornerCheck`.
- `one_lt_cyclicConstant_above` and `cyclicConstant_eq_one_of_le_pW`: K_p > 1 for p > p_W,
  and K_p = 1 for 1 ≤ p ≤ p_W (`cyclicConstant_one` at p = 1).
- `hlawka_one_le_of_le_pW`: constant one in real ℓ_pⁿ for 1 ≤ p ≤ p_W and every n, from
  `hlawka_one_real` at p = 1, `hlawka_of_diagonalMean` with `diagonalMean_exists` for
  1 < p < p_W, and `hlawka_at_pW` at p_W.
- For p > 0 and n ≥ 3 the triple (x, −x, 0) with x ≠ 0 forces C ≥ 1
  (`one_le_of_real_constant`), and for p > 1 the cyclic triples force C ≥ K_p. For p ≥ 1,
  max(1, K_p) works in every finite dimension.
- `complex_hlawka_bound_of_one_le`: for p ≥ 1, K_p works for complex ℓ_p on every finite index
  type, by the circle averaging of `ComplexTransfer` applied to the real bound.
  `one_le_cyclicConstant_of_one_le` gives K_p ≥ 1 for p ≥ 1. For p ≥ 1 and n ≥ 3,
  `real_hlawka_least` identifies K_p as the least real constant.

## Pitfalls

### Interior existence and endpoints

- The odd functional calculus preserves the off-diagonal block structure of
  the Hermitian dilation, but proving this requires tracking the dilation's
  spectral decomposition through the functional calculus.
- The sphere comparison requires normalized inputs. Restore each input's original norm as
  the length of its Mazur image before applying Hilbert Hlawka, and handle zero inputs
  separately.
- The exact 2D trace-norm identity (‖T‖₁² = ‖T‖₂² + 2 normDet(T))
  requires only a two-dimensional domain here; in higher dimensions the p = 1 obstruction
  follows by embedding the 2 × 2 family via zero-padding (not formalized).
- The p = ∞ witness uses signed 3 × 3 diagonal matrices. Among real
  diagonal witnesses, three coordinates are the minimum, because every
  two-dimensional real normed space satisfies Hlawka. The general theorem is not
  formalized here. For the real ℓ_p plane the library covers every finite p ≥ 1.

### Sharp diagonal constant (p ≥ 256)

- Averaging is valid only after localization into the convex box — an
  equal-norm assumption alone does not justify it.
- The total-norm Hessian is essential: singleton Hessians alone miss
  relative radial motions of the three columns.
- |1-t| must stay an absolute value because Mathlib's real rpow of a
  negative base gives |x|^y · cos(πy), not the intended power.
- The cutoff is set by localization, which has 0.004375 of slack at
  p = 256, not by curvature: there b_p/(1200 p d_p) is about 6.96 × 10¹⁰. These estimates
  suffice at 256 without establishing a minimal cutoff.

### Constant one below the critical exponent

- Margins that are comfortable in the bulk shrink to zero towards the
  boundary t₃ = 0 and the vertex. Interval losses that are harmless in the
  bulk become decisive there, so those parts use a point-mass certificate at
  t₃ = 0, separate ratio charts and equality arguments.
- The dual exponent q = log₂ 3 is irrational. To bound x^q for x ≥ 0, first bracket q by
  rational exponents: 2^1054 < 3^665 and 3^306 < 2^485 give 1054/665 < q < 485/306. For
  x > 1 the smaller exponent gives the lower bound, while for 0 < x < 1 it gives the upper
  bound. Integer comparisons certify the rational bounds used in the tables.
  [Exponent bounds](HlawkaSchatten/BelowExponent/Exponents.lean)
- |g_s(t, v)| must keep its absolute value inside the power, for the same
  reason as |1 − t| above: Mathlib's real rpow of a negative base is not
  the intended power.
- Certificate reduction can be costly even for a short proof term. Two design choices limit
  repeated work:
  - The checkers are written in kernel-reduction form.
  - A certificate shared by many cells is proved once and cited; the
    side-cone axis bank is the main example.

### Sharp constant for every p ≥ 1

- `continuousOn_cyclicRatio` treats all t ≥ 0 and assumes p > 1. At p = 1 the denominator
  vanishes at t = 0 but stays positive on [1/2, 2]. Direct calculation on that interval proves
  `cyclicConstant_one`.
- The comparison theorems assume p > p_W strictly. The endpoint, where K_p = 1,
  comes from the below-exponent theorem.
- The quotient requires a positive triple deficit. When the triple deficit vanishes,
  the original bound follows directly from nonnegativity of the pair deficits.
  [Reduction](HlawkaSchatten/AboveExponent/Reduction/SharpReciprocal.lean#L115-L118)

## Code mapping

Each arrow goes from a module to its direct project imports. For results 1 and 2 the lists
below omit only external imports. Result 1 uses `PalomarHlawkaSchatten` at the boundary and
`HlawkaSchatten` in the library. Result 2 uses `PalomarHlawkaSchatten.ConstructionDiagonal`
and `HlawkaSchatten.DiagonalConstruction` respectively. Results 3 and 4 both use
`HlawkaSchatten.LpThreshold` at the boundary.

The third result adds `_exponent` to the mission's `hlawka_holds_below`, giving
`HlawkaSchatten.LpThreshold.hlawka_holds_below_exponent`. Its Solution states it from
[the unconditional theorem](HlawkaSchatten/BelowExponent/Complete.lean),
`HlawkaSchatten.BelowExponent.hlawka_holds_below_exponent`. The two refined vertex
assemblies are [middle and band](HlawkaSchatten/BelowExponent/Vertex/CurvatureCut/VcComplete.lean)
and [side](HlawkaSchatten/BelowExponent/Vertex/SideCutCorners/DepthEndsComplete.lean).
The corner charts meet in [the full corner theorem](HlawkaSchatten/BelowExponent/G3Wider.lean).

### Existence proof library

Modules are under `HlawkaSchatten/`.

```text
Classification → EndpointObstruction, Final, TraceEndpoint
EndpointObstruction → GapComparison
TraceEndpoint → HilbertSchmidt, SchattenNorm
Final → MazurGapComparison, Variational
MazurGapComparison → HilbertHlawka
Variational → HermitianDilation, HilbertSchmidt
HilbertSchmidt → HilbertHlawka, SchattenNorm
HilbertHlawka → GapComparison
GapComparison → Basic, GapComparison.Defs
HermitianDilation → HermitianSpectral, SchattenNorm
HermitianSpectral → SpectralLift
SpectralLift → ScalarRatio
ScalarRatio → ScalarBregman
ScalarBregman → Basic

Outside Classification, imported by HlawkaSchatten.lean
ScalarHlawka → GapComparison
```

### Diagonal construction library

Modules are under `HlawkaSchatten/DiagonalConstruction/`; the qualified ones are from the
existence library, and the first line is the entry module one level up.

```text
HlawkaSchatten.DiagonalConstruction → ComplexTransfer, CyclicWitness, DiagonalNorm
DiagonalNorm → Basic, HlawkaSchatten.HermitianDilation
ComplexTransfer → BoxConvexity, CircleProjection
CircleProjection → Basic
BoxConvexity → BoxHessian, OrbitAveraging
BoxHessian → BoxCoordinates, CurvatureEstimate
BoxCoordinates → BoxGeometry
CurvatureEstimate → HessianBounds
HessianBounds → BoxGeometry, NormHessian
NormHessian → Basic
BoxGeometry → Localization
OrbitAveraging → DimensionReduction, Localization
DimensionReduction → Sparsification, WeightedCoordinates
WeightedCoordinates → Basic
Localization → Coordinates
Coordinates → Confinement
Confinement → Normalization, TailEstimates
Normalization → Basic
TailEstimates → ScalarEnvelope
ScalarEnvelope → CyclicWitness, ScalarBounds
CyclicWitness → Cyclic
Cyclic → Basic
ScalarBounds → Basic, WeightedConvex, HlawkaSchatten.ScalarBregman
Basic → CoordinateNorm, HlawkaSchatten.GapComparison
```

The existence entry point is `Classification.lean`; the diagonal entry
point is `HlawkaSchatten/DiagonalConstruction.lean`. The top-level
`HlawkaSchatten.lean` aggregates both libraries. The third Solution imports
`HlawkaSchatten.BelowExponent`. The fourth imports `HlawkaSchatten.AllExponents.BestConstant`
and `HlawkaSchatten.AllExponents.ComplexDiagonal`. `HlawkaSchatten.lean` imports none of these.

### Below-exponent proof library

Names below are relative to `HlawkaSchatten/BelowExponent/` unless qualified. Each arrow
points from a module to a selection of its direct imports.

```text
ConstructionDiagonalBelowExponentSolution → BelowExponent → Complete
Complete → Assembly, RegionalCertificates,
           Vertex/CurvatureCut/VcComplete, Vertex/SideCutCorners/DepthEndsComplete
Assembly → Euclidean, StableLaw
StableLaw → ParetoApproximation, StableLimit
ParetoApproximation → StableMoments
StableLimit → StableMoments
StableMoments → Transfer, FractionalMoment
Transfer → RouteT
RouteT → Boundary, Coverage, Exponents, Norming, Reduction, Symmetry
Norming → Defs, Target
Reduction → Defs, Intersection
Target → HlawkaSchatten/DiagonalConstruction/CoordinateNorm, HlawkaSchatten/GapComparison/Defs
```

**Mathematical assembly.** The regional theorems give the row
inequality on the ordered chamber. The endpoint argument uses the
resulting simplex estimate, and the stable-law argument extends the
exponent range. These are proof steps. The diagram above is the
import map from the current Solution.

| Region | Lean theorem |
|---|---|
| Bulk | [`rowAt_bulk_of_e2_and_center`](HlawkaSchatten/BelowExponent/AdaptiveCoverage.lean#L36) · [inputs supplied here](HlawkaSchatten/BelowExponent/RegionalCertificates.lean#L55) |
| Facet interior | [`rowAt_facetInterior_adaptive`](HlawkaSchatten/BelowExponent/FacetArchive/Complete.lean#L23) |
| Edge junction | [`rowAt_edgeJunction`](HlawkaSchatten/BelowExponent/BalancedJunctions.lean#L25) |
| Balanced edge | [`rowAt_g1`](HlawkaSchatten/BelowExponent/G1Complete.lean#L233) |
| Facet strip | [`rowAt_facetStrip_runs`](HlawkaSchatten/BelowExponent/FSlabRuns.lean#L191) |
| Deep facet | [`rowAt_deepFacet_adaptive`](HlawkaSchatten/BelowExponent/FacetG2/Complete.lean#L602) |
| Vertex middle | [`rowAt_vertexMiddle_optimized`](HlawkaSchatten/BelowExponent/Vertex/CurvatureCut/VcComplete.lean#L33) |
| Vertex band | [`rowAt_vertexBand_optimized`](HlawkaSchatten/BelowExponent/Vertex/CurvatureCut/VcComplete.lean#L38) |
| Vertex side | [`rowAt_vertexSide_depth_ends`](HlawkaSchatten/BelowExponent/Vertex/SideCutCorners/DepthEndsComplete.lean#L88) |
| Vertex edge | [`rowAt_vertexEdge_balanced`](HlawkaSchatten/BelowExponent/G3EdgeComplete.lean#L22) |
| Vertex corner | [`rowAt_vertexCorner_balanced`](HlawkaSchatten/BelowExponent/G3Wider.lean#L35) |

The module names use historical labels. E2 is the bulk tangent cover,
F0–F2 the facet prisms, F the facet strip, G1 the balanced edge, G2 the
deep facet and G3 the vertex corner. VC covers the middle and band,
and SC the vertex side. Search programs supply witness data. Lean
verifies the certificates and their covers.


### Written and formal certificates

The written argument, which is not part of this repository, uses fixed
partitions in the bulk, facet interior and deep facet. Lean instead uses the
E2 tangent tree in the bulk, the F0–F2 prisms on the facet and adaptive upper
and tip prisms in G2. Lean treats the edge junction and vertex edge as separate
regions (`rowAt_edgeJunction`, `rowAt_vertexEdge_balanced`). The edge junction uses the
balanced edge limit and its overlap estimate. The vertex edge uses the balanced edge limit
for τ ≤ 3/4 and three vertex charts for τ ≥ 3/4. The balanced edge and facet strip use
slab bounds; the strip uses knot charts at both ends of each constant-weight run. At the vertex,
the middle, band and side proofs join curvature estimates to checked outer points. The side
also uses a near-cone cover, using only its two end layers in normalized depth (102 of its 510 generated
cells, which cite a shared bank of checked axis bounds).
The G3 corner joins its head, central and side charts, and the central chart splits at
σ = 1/20 and σ = 3/20 into three ranges. The
[certificate guide](scripts/certificates/README.md) gives the inputs,
regeneration commands and final row theorem for each of the eleven regions.

The Lake configuration turns auto-bound implicit names off and Mathlib's standard linters on. Most
generated below-exponent modules keep the settings they were written under, set at
the top of each file: implicit auto-bound names on and, where Mathlib is in
reach, Mathlib's standard linter set off, since the generated data files
have long literal lines. Some maintained modules keep the library defaults instead:
`Complete.lean` uses them, and `G3PowerCore.lean` sets no options and inherits the Lake
configuration. The four modules added on 2026-12-18 (`FSlabRuns`, `Vertex/SideDepthInterpolation`,
`Vertex/SideConeDepthEnds` and `Vertex/SideCutCorners/DepthEndsComplete`) use the generated
modules' settings. [Lake configuration](lakefile.toml)

### Above-exponent proof library

| Role | Module |
|---|---|
| Bound for p ≥ p_W | `HlawkaSchatten.AboveExponent.FullRange` (finite part `FiniteRange`, ray `UpperRay.RayActualCloseV2`) |
| Optimality | `HlawkaSchatten.AboveExponent.Optimality.{LowerBounds,Assembly,BelowThreshold}` |
| Above-exponent entry point | `HlawkaSchatten.AboveExponent` (imports `FullRange` only); since `eaf7c111` the Solution reaches `FullRange` through `AllExponents.BestConstant` instead |
| Complex diagonal | `HlawkaSchatten.AllExponents.ComplexDiagonal` (circle averaging from `DiagonalConstruction.ComplexTransfer`; sharpness and attainment from `DiagonalConstruction` for p > 1, with separate arguments at p = 1) |
| Challenge / Solution | `ConstructionDiagonalSynthesis{Challenge,Solution}` |
| Cell coverage | `HlawkaSchatten.AboveExponent.Checks.CornerHull.{IntegerCheck,Geometry}` and 35 `...Checks.Main{Floor,Low,Peak}Hulls.CellNNN.hull` |
| Least constant for p ≥ 1 | `HlawkaSchatten.AllExponents.FromCritical` assumes the bound at p_W. `ConstantOne` supplies it from result 3. `BestConstant` uses `ConstantOne` through p_W and `AboveExponent.FullRange.least_constant` above it. |
| Below-exponent dependency | `HlawkaSchatten.BelowExponent.Complete` (the endpoint); `StableLaw` and `Euclidean` (the transfer and `hilbert_hlawka`) through `AllExponents.FromCritical` |
| Exact final entry points | `HlawkaSchatten.AllExponents.{diagonal_hlawka_bound, diagonal_hlawka_sharp, cyclic_maximum_attained}` and `HlawkaSchatten.AllExponents.real_hlawka_least` (from `best_constant_every_exponent`, which applies `...FullRange.least_constant` above p_W) |

The proof uses bounds valid on whole intervals of p. For the earlier version with separate
certificates on small intervals (`a44077be` to `c692cbe9`), its p ≥ 2 statement and its
validation, see [Local checks](VERIFICATION.md#local-checks).

Frozen proof source: [eaf7c111](https://github.com/savarin/hlawka-schatten/tree/eaf7c11184616c84e1acf9cc9b33115672bf97b5).
The Challenge imports only Mathlib and repeats all ten definitions, including the
construction's diagonal Schatten norm; its SHA-256 is
`0817f687c64987c1b084eb8003b25d463f98dc928ee4cdfd587a254a7c62e569`.
The fourth Challenge states the complex diagonal case directly, proved without external
hypotheses. The library also keeps `complex_isLeast_of_public`, an earlier conditional route
that the Challenge does not use: it derives the least constant valid simultaneously in all
finite-dimensional complex ℓ_p spaces from that conclusion for p ≥ 2 and a transfer theorem
for p > 1 that applies whenever K_p works in real dimension three.
Times, memory and check outcomes: see [Local checks](VERIFICATION.md#local-checks).
