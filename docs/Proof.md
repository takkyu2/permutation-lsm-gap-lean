# Proof Roadmap and Applicability Conditions

[Overview](../README.md) · [Independent specification](../Challenge.lean) · [Proofs](../Solution.lean) · [Verification and reproduction](Verification.md)

All 59 target statements live in namespace `LSM` inside
[`Challenge.lean`](../Challenge.lean) (which imports only `Mathlib`), and their
proofs are exported by [`Solution.lean`](../Solution.lean) from the 119
modules under `Perm/`. All model definitions on the solution side are collected
in [`Perm/Model.lean`](../Perm/Model.lean) in identical order without importing
`Challenge.lean`.

Variational infima use `LSM.bottom W B P = sInf {r | ∃ x, P x ∧ 0 < W x ∧ B x / W x = r}`.
Lower-bound proofs establish nonemptiness of the feasible set; upper-bound
proofs establish boundedness below and exhibit a strictly positive-norm trial
vector. When a restricted sector is empty, the real-valued `sInf` is not given
a physical gap interpretation; in particular, in `LSM.Raw.dressed_twist`, an
empty standard sector forces $p_{\mathrm{d}} = 0$, making the product
inequality $p_{\mathrm{d}} \Delta_{\mathrm{st}} \le k^2 a / 2$ hold vacuously.

## 1. Label projections, lattice $f$-sum, and the real degenerate doublet

### Reynolds projection and standard-sector multiplicity

[`Perm/Project.lean`](../Perm/Project.lean) proves self-adjointness and
absorption laws for finite-group averages on a complex inner product space $E$.
Subtracting the full symmetric-group average $P_{\mathrm{B}}$ from the
stabilizer average $P_{\mathrm{Stab}(i)}$ produces an orthogonal projection
$Q_i$ whose range is `st L i`, consisting of vectors with $P_{\mathrm{B}} z = 0$
that are invariant under all permutations fixing $i$. Whenever $H$ is linear
and commutes with relabeling, $[Q_i, H] = 0$, and nonnegativity of
$\langle x, H x \rangle$ ensures $\mathrm{en}\thinspace H (Q_i x) \le \mathrm{en}\thinspace H x$.

[`Perm/Standard.lean`](../Perm/Standard.lean) recovers an equivariant zero-sum
family from any tagged vector by permuting labels and proves the operator
identity $(N - 1) \sum_{i \in I} Q_i = N \thinspace \mathrm{id}$ on the full
standard isotypic subspace `standard L`. Summing squared norms and energies
over $i \in I$ proves equality of the tagged gap and the full standard-sector
gap (`LSM.multiplicity`) with no restriction on multiplicity.

### Gram matrix, two-orientation $f$-sum, and density-coupled baths

For any equivariant family of unit vectors $V_i$ ($i \in I$) with $N > 1$,
$P_{\mathrm{B}} V_i = \bar{V}$ and all off-diagonal Gram entries equal
$(S - 1) / (N - 1)$, where $S = \lVert \sum_j V_j \rVert^2 / N$.
[`Perm/Gram.lean`](../Perm/Gram.lean) and
[`Perm/Coefficients.lean`](../Perm/Coefficients.lean) deduce that for every
zero-sum weight vector $\chi : I \to \mathbb{C}$,

$$
\Bigl\lVert \sum_{i \in I} \chi_i V_i \Bigr\rVert^2
  = \frac{N - S}{N - 1} \sum_{i \in I} \lvert \chi_i \rvert^2,
\qquad
\lVert Q_i V_i \rVert^2 = 1 - \frac{S}{N}.
$$

[`Perm/Fsum.lean`](../Perm/Fsum.lean) combines $+q$ and $-q$ boosts under
`Nearest H U D T B q`: $H = D - \sum_j (T_j + B_j)$, $T_j^* = B_j$, pairwise
commuting unitaries $U_i$ commuting with $D$, and $T_j U_i = e^{i q \delta_{ij}} U_i T_j$,
$B_j U_i = e^{-i q \delta_{ij}} U_i B_j$ (no positivity of hopping is assumed).
Off-diagonal cross terms cancel identically between $+q$ and $-q$, yielding

$$
\frac{M_+ + M_-}{2} = (1 - \cos q)\thinspace \kappa_x \sum_{j \in I} \lvert \chi_j \rvert^2
$$

for $F = \sum_j \chi_j U_j$ (`LSM.two_directions`). Applying the variational
principle to $Q_i U_i \Omega$ and $Q_i U_i^{-1} \Omega$ (which share the same
squared norm $1 - S(q)/N$) and dividing when $S(q) < N$ yields `LSM.nearest`
without assuming reality or simplicity of $\Omega$.

[`Perm/Bath.lean`](../Perm/Bath.lean), [`Perm/BathHops.lean`](../Perm/BathHops.lean),
and [`Perm/Lattice.lean`](../Perm/Lattice.lean) instantiate this framework on
$\ell^2((\mathbb{Z}/L\mathbb{Z})^I; F)$ for any complex inner product space $F$
(not necessarily finite-dimensional or complete), any real hopping $t \in \mathbb{R}$,
and any occupation-dependent symmetric operator $W(n(x))$ (`LSM.Bath.density_bath`).
[`Perm/Residual.lean`](../Perm/Residual.lean) and
[`Perm/Approx.lean`](../Perm/Approx.lean) prove the finite-residual inequality

$$
(N - S_z) \Delta_{\mathrm{st}} \le (N - 1)\bigl[(1 - \cos q)\thinspace \kappa_z + 2 \lVert H z \rVert\bigr]
$$

for any normalized symmetric vector $z$, passing to the limit along any
nontrivial filter at fixed $L$ in `LSM.Bath.threshold`.

### Real structure and degenerate-ground directional asymmetry

[`Perm/Doublet.lean`](../Perm/Doublet.lean) and
[`Perm/Adjoint.lean`](../Perm/Adjoint.lean) analyze two particles on a
three-site ring coupled to a shared two-level system (18 basis states in the
momentum and $\sigma_y$ eigenbasis, at unit hopping and coupling). The
antiunitary involution $J$ combines complex conjugation, momentum reversal, and
bath sign flip, commuting with $H$ and mapping $F_+ \mapsto F_-$. For the root
$s \in [1/2, 1]$ of $P(s) = (s(s + 3) - 2)((s + 6)^2 - 2) - s(s + 6)$, an
explicit 6-component eigenstate $z$ with entries $a = 2((s + 6)^2 - 2)$,
$b = s((s + 6)^2 - 2)$, $c = s(s + 6)$, and $d = 2s$ has support disjoint from
$Jz$. Augmenting $z + Jz$ by $1$ on the remaining 6 basis states yields a
strictly positive supersolution proving $H(s) \ge 0$ globally on $\mathbb{C}^{18}$
via edgewise Cauchy–Schwarz inequalities, while the directional numerators
satisfy $M_+ - M_- = -6 r^2 (b - d)^2 < 0$ (whereas $Jz = z$ forces $M_+ = M_-$).

## 2. True ground-state twist curvature, two-color winding, and dressed weight

### Perron–Frobenius positivity and $C^2$ curvature formula

[`Perm/Raw.lean`](../Perm/Raw.lean) defines finite connected configuration
graphs `Hopping V A` with strictly positive rates $t_e > 0$ on every oriented
physical transition $e : u_e \to v_e$ and arbitrary real diagonal $D$. Parallel
transitions and self-loops are permitted; in bath models a vertex records both
particle and bath configurations.

1. [`Perm/Perron.lean`](../Perm/Perron.lean) establishes attainment of the
   zero-flux ground energy on the unit sphere, replaces a minimizer by its
   modulus, and uses the real stationarity equation together with $t_e > 0$ and
   graph connectivity to prove strict positivity $p_v > 0$.
2. Setting $\mu_v = p_v^2$ and $c_e = t_e p_{u_e} p_{v_e}$,
   [`Perm/Transform.lean`](../Perm/Transform.lean) and
   [`Perm/RawBand.lean`](../Perm/RawBand.lean) prove the exact ground-state
   transformation
   $`\mathcal{H}_A(p z) - E(0) \lVert p z \rVert^2 = \sum_{e : u_e \to v_e} c_e \lvert e^{i A d_e} z_{v_e} - z_{u_e} \rvert^2`$,
   immediately yielding simplicity of $p$ and invariance of $p$ under all
   zero-flux graph symmetries.
3. [`Perm/Implicit.lean`](../Perm/Implicit.lean) proves injectivity of the real
   differential of $(A, z, \lambda) \mapsto (A, \mathcal{L}_A z - \lambda \mu z, \sum_v \mu_v z_v)$
   at $(0, 1, 0)$ and applies the finite-dimensional inverse function theorem to
   obtain a $C^2$ local eigenbranch. [`Perm/GroundBand.lean`](../Perm/GroundBand.lean)
   uses compactness on the mean-zero unit sphere to show that this $C^2$ branch
   coincides with the global variational minimum $E(A) - E(0)$ in a neighborhood
   of $A = 0$.
4. [`Perm/Curvature.lean`](../Perm/Curvature.lean) and
   [`Perm/RawGeometry.lean`](../Perm/RawGeometry.lean) use $E'(0) = 0$ and
   L'Hôpital's rule on $(E(A) - E(0)) / A^2$ to prove
   $E''(0)/2 \le \sum_e c_e \lvert i d_e + b_{v_e} - b_{u_e} \rvert^2$ for every
   complex tangent $b$, with equality on the true branch. Separating real and
   imaginary parts forces the real part of the normalized parallel-transport
   tangent to vanish, leaving $\dot{\Omega}(0) = i f p$ with unique mean-zero
   minimizer $f$ and quantum metric $g_{AA} = \sum_v p_v^2 f_v^2$
   (`LSM.Raw.curvature_formula`).

### Two-color winding LSM vs. dressed standard-sector bound

Under [`LSM.Raw.Winding`](../Challenge.lean#L298)
([`Perm/Motion.lean`](../Perm/Motion.lean), [`Perm/RawSym.lean`](../Perm/RawSym.lean),
[`Perm/Winding.lean`](../Perm/Winding.lean),
[`Perm/RawWinding.lean`](../Perm/RawWinding.lean)), uniqueness of $p$ and $f$
makes both invariant under translation $T$ and all color-preserving label
permutations. For $X_C = \sum_{i \in C} x_i$ and $k = 2\pi / L$, the trial
state $z = p e^{i k (X_C + f)}$ transforms by $e^{i k \lvert C \rvert}$ under
$T$ and obeys $\lvert e^{i y} - 1 \rvert^2 \le y^2$ on every edge, yielding
$\Delta_C(k \lvert C \rvert) \le k^2 E_C''(0) / 2$.
[`Perm/Scope.lean`](../Perm/Scope.lean) proves vanishing iff $L \mid \lvert C \rvert$
(`LSM.Raw.winding_lsm`) and characterizes the bosonic inclusion
(`LSM.Raw.boson_scope`, `LSM.Raw.all_labels`).
[`Perm/SplitColor.lean`](../Perm/SplitColor.lean) splits a single-color state
into its bosonic average and tagged standard remainder, preserving momentum and
yielding $\Delta_{\{i\}}(q) = \min(\Delta_{\mathrm{B}}(q), \Delta_{\mathrm{st}, i}(q))$
(`LSM.Raw.single_label`).

For equivariant one-particle twists (`LSM.Raw.Tagged`, without assuming
translation invariance), [`Perm/GraphProject.lean`](../Perm/GraphProject.lean),
[`Perm/Dressed.lean`](../Perm/Dressed.lean),
[`Perm/Transfer.lean`](../Perm/Transfer.lean),
[`Perm/RawDressed.lean`](../Perm/RawDressed.lean), and
[`Perm/FullDressed.lean`](../Perm/FullDressed.lean) show that $f_i$ and
$V_i = e^{i k (x_i + f_i)}$ are equivariant, $Q_i(p V_i) = p (V_i - \bar{V})$
has squared norm $p_{\mathrm{d}}$, and $p_{\mathrm{d}} \Delta_{\mathrm{st}} \le k^2 E_i''(0) / 2$,
while contraction of $Q_i$ and the triangle inequality give the lower bounds on
$\sqrt{p_{\mathrm{d}}}$ in terms of $g_{AA}$ for both $f_i$ and the centered
phase $f_i - \bar{f}$ (`LSM.Raw.dressed_twist`).

### Necessity of per-edge positivity

[`Perm/Signed.lean`](../Perm/Signed.lean) and
[`Perm/SignedFail.lean`](../Perm/SignedFail.lean) treat the signed two-route
ring $\mathcal{H}_A(z) = C(A, z) - b^{-2} C(b A, z)$ with $b = 1 - L$ for every
$L \ge 3$. Although the combined zero-flux hopping rate $1 - b^{-2}$ is
strictly positive, discrete Fourier decomposition shows that the ground band
near $A = 0$ is $2(1 - \cos A) - b^{-2} \cdot 2(1 - \cos(b A))$, which has
$E''(0) = 0$ while the gap at momentum $k$ is $(1 - b^{-2}) \cdot 2(1 - \cos k) > 0$
(`LSM.Signed.path_signs`).

## 3. Translation-invariant lattice counterexamples

Write $D_{\mathrm{disp}}(a) = 2(1 - \cos a)$ and $k = 2\pi / L$. Every model
takes the twist derivative at fixed finite $(N, L)$ first and the large-system
limit afterward.

### Vacancy/cut seat model (`LSM.Seat`)

Configurations are $(h, p) \in (\mathbb{Z}/L\mathbb{Z}) \times S_N$, where $h$
marks the start of an $N$-seat block ($d = 1$ gives one vacancy at $h - 1$;
$d = 0$ leaves a neutral cut marker) and $p$ assigns labels to seats
$0, \ldots, N - 1$. Adjacent seat exchanges act at rate $J$ on the open chain
and collective shifts of $h$ act at rate $v$.

- [`Perm/Interval.lean`](../Perm/Interval.lean) embeds the $N$-site open path
  by even reflection into the $2N$-cycle and proves its exact spectral gap
  $D_{\mathrm{disp}}(\pi / N)$, attained by the first cosine mode.
- [`Perm/Seat.lean`](../Perm/Seat.lean), [`Perm/SeatGap.lean`](../Perm/SeatGap.lean),
  and [`Perm/SeatFull.lean`](../Perm/SeatFull.lean) identify the tagged and
  full standard sectors, proving $\Delta_{\mathrm{st}} = J D_{\mathrm{disp}}(\pi/N)$.
- [`Perm/Flux.lean`](../Perm/Flux.lean), [`Perm/Unique.lean`](../Perm/Unique.lean),
  [`Perm/Statistics.lean`](../Perm/Statistics.lean), and
  [`Perm/Position.lean`](../Perm/Position.lean) prove that for $J, v > 0$ and
  $\lvert A \rvert < k/2$, the phase vector $\Omega_i(A) = e^{-i A r_i}$ with
  $r_i = p(i) - (N - 1)/2$ cancels every exchange phase, uniquely achieves
  $E(A) = v D_{\mathrm{disp}}(A)$, and gives $a = 2v$,
  $g_{AA} = (N^2 - 1)/12$, pointwise vanishing of the dressed standard
  component ($p_{\mathrm{d}} = 0$), uniform one-body density, and
  $S(N, N + 1) = 1/N$, $S(N, N) = 0$.
- [`Perm/Limits.lean`](../Perm/Limits.lean) and
  [`Perm/Counter.lean`](../Perm/Counter.lean) establish the ratio limit
  $J / (4v)$ and the two impossibility theorems (`LSM.Seat.no_metric_test` at
  fixed $v = 1$, and `LSM.Seat.no_ratio_test` comparing $J = 1$ and $J_n = 1/N$
  at common $v_n = 1/N$).

### Fixed-rate movable obstacle model (`LSM.Block`)

On $X = (\mathbb{Z}/(M + 1)\mathbb{Z}) \times (\mathbb{Z}/M\mathbb{Z})^N$
($L = M + 1$), particles hop freely with arbitrary multiple occupancy on the
$M$-site open interval behind the obstacle at rate $t/2$ from each endpoint,
and the obstacle advances by one site at rate $v$ whenever its front site is
empty (zero-displacement self-loop when blocked).
[`Perm/Fiber.lean`](../Perm/Fiber.lean),
[`Perm/Obstacle.lean`](../Perm/Obstacle.lean),
[`Perm/Tensor.lean`](../Perm/Tensor.lean),
[`Perm/BlockGap.lean`](../Perm/BlockGap.lean),
[`Perm/UniformFull.lean`](../Perm/UniformFull.lean), and
[`Perm/BlockFull.lean`](../Perm/BlockFull.lean) establish connectivity,
equality of tagged and full standard gaps, and the all-non-symmetric lower
bound $t D_{\mathrm{disp}}(\pi/M)$ by tensor-product variance decomposition on
each obstacle slice.
[`Perm/BlockMotion.lean`](../Perm/BlockMotion.lean) and
[`Perm/BlockCost.lean`](../Perm/BlockCost.lean) evaluate the trial phase
$f_i = N^{-1} \sum_j r_j - r_i$, which vanishes identically on obstacle moves
and leaves residual $\pm 1/N$ on particle hops, giving
$0 \le a \le 2t(M - 1)/(NM)$.
[`Perm/BlockDensity.lean`](../Perm/BlockDensity.lean),
[`Perm/FixedDensity.lean`](../Perm/FixedDensity.lean),
[`Perm/BlockForm.lean`](../Perm/BlockForm.lean), and
[`Perm/AllDensity.lean`](../Perm/AllDensity.lean) derive
$S = 1 + (N - 1)/M^2$ and the arbitrary-positive-density limits
(`LSM.Block.positive_density`, `LSM.Block.fixed_density`).

### Auxiliary-free pure-boson ring (`LSM.Pure`)

On $X = (\mathbb{Z}/L\mathbb{Z})^L$ for $N = L = n + 122$, set
$w = \lfloor \sqrt{L - 1} \rfloor + 1 = \lceil \sqrt{L} \rceil$, $M = L - w$,
$\eta = e^{-w}$, and define the probability distribution

$$
\pi(x) = \frac{\eta}{L^L} + \frac{1 - \eta}{L} \sum_{y \in \mathbb{Z}/L\mathbb{Z}} \frac{\mathbf{1}_{\{\forall i,\thinspace (x_i - y) \bmod L < M\}}}{M^L},
\qquad
p(x) = \sqrt{\pi(x)} > 0.
$$

[`Perm/Particle.lean`](../Perm/Particle.lean) and
[`Perm/DensityOnly.lean`](../Perm/DensityOnly.lean) set hopping $t = 1$ and
diagonal $D(x) = \sum_{x' \sim x} p(x') / p(x)$, proving that equal-density
configurations are related by label permutations, so $D(x)$ depends solely on
the site-occupation profile and is translation-invariant.
[`Perm/Arc.lean`](../Perm/Arc.lean),
[`Perm/Distribution.lean`](../Perm/Distribution.lean), and
[`Perm/ArcDensity.lean`](../Perm/ArcDensity.lean) prove uniform one-body
density and $S \le 1 + (L - 1) w^2 / M^2 \le 3$.
[`Perm/ArcPath.lean`](../Perm/ArcPath.lean),
[`Perm/CircleProduct.lean`](../Perm/CircleProduct.lean),
[`Perm/ArcMix.lean`](../Perm/ArcMix.lean), and
[`Perm/ArcGap.lean`](../Perm/ArcGap.lean) bound the edge weight $p(x) p(x')$
from below by the sum over covering layers containing both endpoints, yielding
the non-symmetric lower bound
$\min\{D_{\mathrm{disp}}(\pi/M), D_{\mathrm{disp}}(2\pi/L)\} \ge D_{\mathrm{disp}}(\pi/L)$
(`LSM.Pure.arc_bound`, `LSM.Pure.particle_model`).

For the curvature upper bound, [`Perm/Cuts.lean`](../Perm/Cuts.lean) chooses a
covering arc origin $y(x)$ whenever one exists (and $y = 0$ otherwise) and
evaluates the trial phase $f_i = L^{-1} \sum_j r_j - r_i$ with
$r_i = (x_i - y(x)) \bmod L$. On transitions where both endpoints are covered
with origins at cyclic distance $< w$, the common shift cancels and leaves
residual $1/L$. [`Perm/Counting.lean`](../Perm/Counting.lean) bounds the number
of configurations covered by two arcs at distance $\ge w$ (intersection size
$2M - L$) by $M (2M - L)^{L - 1}$, while
[`Perm/Exceptional.lean`](../Perm/Exceptional.lean) bounds uncovered-endpoint
edges using $\delta = e^{-w/2} = \sqrt{\eta}$. Together,
[`Perm/ArcCost.lean`](../Perm/ArcCost.lean),
[`Perm/ArcSequence.lean`](../Perm/ArcSequence.lean), and
[`Perm/ArcLimit.lean`](../Perm/ArcLimit.lean) prove

$$
0 \le a \le \frac{2}{L} + 2L(2 + L^2)(2L + 1)^2 e^{-w/2},
$$

yielding $\limsup L a \le 2$, $\liminf L^2 \Delta_{\mathrm{st}} \ge \pi^2$,
and failure of every $B k^2 a / 2 + o(L^{-2})$ bound (`LSM.Pure.particle_limit`).

## 4. Unit-occupancy ring exchange and self-contained two-row $S_N$ theory

In `LSM.Ring`, [`Perm/Site.lean`](../Perm/Site.lean) proves that the physical
all-to-all site-transposition exchange equals the right-action label exchange
$\mathcal{T}(z) = \tfrac{1}{4} \sum_{i, j} \lVert R_{(ij)} z - z \rVert^2$
(`LSM.Ring.site_hamiltonian`).

- **Minimal support and spectral ordering:**
  [`Perm/Tableaux.lean`](../Perm/Tableaux.lean) and
  [`Perm/Minimal.lean`](../Perm/Minimal.lean) select inside any nonzero
  right-invariant non-symmetric subspace a minimizer $z$ of $H$ whose support
  label set $S$ has minimal cardinality $m$, proving that $z$ is harmonic on
  $S$ (`eraseSum S i z = 0`).
  [`Perm/Transpositions.lean`](../Perm/Transpositions.lean) and
  [`Perm/Levels.lean`](../Perm/Levels.lean) prove the exact decomposition
  $\mathcal{T}(z) = m(N - m + 1) \lVert z \rVert^2 + \tfrac{1}{4} \sum_{i, j \in S} \lVert R_{(ij)} z - z \rVert^2$
  for $1 \le m < N$, ruling out $m = N - 1 > 2$ by a transposition sign
  contradiction so that $\mathcal{T}(z) = 2(N - 1) \lVert z \rVert^2$ occurs
  only for $m = 2$ symmetric pair-harmonic vectors (`Pair`).
  [`Perm/Single.lean`](../Perm/Single.lean), [`Perm/Pair.lean`](../Perm/Pair.lean),
  and [`Perm/Ordering.lean`](../Perm/Ordering.lean) evaluate the exact rotation
  floors $N\varepsilon + J D_{\mathrm{disp}}(2\pi/N)$ and $2(N - 1)\varepsilon$,
  proving `LSM.Ring.crossing`, `LSM.Ring.strict_exclusion`, and
  `LSM.Ring.four_site_switch`.
- **Self-contained irreducibility and Laplacian identification:**
  [`Perm/Casimir.lean`](../Perm/Casimir.lean) and
  [`Perm/Exhaust.lean`](../Perm/Exhaust.lean) identify `sector ST` and
  `sector Pair` with the full eigenspaces of the complete-transposition
  Laplacian at eigenvalues $N$ and $2(N - 1)$ (`LSM.Ring.full_eigenspaces`).
  [`Perm/Stable.lean`](../Perm/Stable.lean),
  [`Perm/Split.lean`](../Perm/Split.lean),
  [`Perm/Tabloid.lean`](../Perm/Tabloid.lean),
  [`Perm/Correlation.lean`](../Perm/Correlation.lean),
  [`Perm/Irreducible.lean`](../Perm/Irreducible.lean),
  [`Perm/Intertwine.lean`](../Perm/Intertwine.lean),
  [`Perm/TwoRow.lean`](../Perm/TwoRow.lean), and
  [`Perm/Seeds.lean`](../Perm/Seeds.lean) prove that every nonzero harmonic
  two-row vector generates an irreducible right $S_N$-module, that all nonzero
  copies of fixed row length $m$ are equivariantly isomorphic, and that
  explicit column-difference seeds generate $[N - 1, 1]$ and $[N - 2, 2]$
  (`LSM.Ring.irreducible_rows`, `LSM.Ring.row_models`, `LSM.Ring.hook_generator`,
  `LSM.Ring.square_generator`).
- **All five $S_4$ floors:** [`Perm/Four.lean`](../Perm/Four.lean) and
  [`Perm/FourLevels.lean`](../Perm/FourLevels.lean) determine all five exact
  floors $0, 10, 6, 8, 24$ at $N = 4, J = 3, \varepsilon = 1$
  (`LSM.Ring.five_floors`).

## 5. Four-particle five-site repulsive Bose–Hubbard ring

On $X = (\mathbb{Z}/5\mathbb{Z})^4$ (625 configurations),
[`Perm/Bose.lean`](../Perm/Bose.lean) equates the pairwise coincidence count
`hits x` to $\sum_a \binom{n_a(x)}{2}$ (`LSM.BH.onsite_pairs`).
[`Perm/BHGraph.lean`](../Perm/BHGraph.lean) and
[`Perm/BHStrict.lean`](../Perm/BHStrict.lean) apply the finite-graph Perron
theorem to prove strict positivity, translation invariance, symmetry, and
simplicity of the ground state for every finite $U \in \mathbb{R}$, strictly
below the non-symmetric bottom (`LSM.BH.symmetric_ground`,
`LSM.BH.energy_reference`).

[`Perm/Characters.lean`](../Perm/Characters.lean),
[`Perm/Table.lean`](../Perm/Table.lean),
[`Perm/Decompose.lean`](../Perm/Decompose.lean), and
[`Perm/LabelTypes.lean`](../Perm/LabelTypes.lean) construct the five orthogonal
central idempotents $P_\lambda = (d_\lambda / 24) \sum_{g \in S_4} \chi_\lambda(g) R_g$,
show that the central transposition sum $K$ takes distinct eigenvalues
$6, 2, 0, -2, -6$ on the five sectors, and identify every $K$-eigenspace
pointwise across all 625 configurations (including colliding orbits) via
$u_x(g) = z(x \circ g)$ (`LSM.BH.character_table`,
`LSM.BH.orthogonal_projections`, `LSM.BH.decomposition`, `LSM.BH.label_types`).

[`Perm/FreeBound.lean`](../Perm/FreeBound.lean) and
[`Perm/FreeGas.lean`](../Perm/FreeGas.lean) establish the exact $U = 0$
ground energy $-8$ and non-symmetric gap $D_{\mathrm{disp}}(2\pi/5)$ attained
in $[3, 1]$ (`LSM.BH.free_particles`).

For $U = 1000$, let $P$ project onto the 120 collision-free configurations and
$R = I - P$ onto the 505 colliding configurations.
[`Perm/Hops.lean`](../Perm/Hops.lean), [`Perm/Collisions.lean`](../Perm/Collisions.lean),
[`Perm/Boards.lean`](../Perm/Boards.lean),
[`Perm/Itinerary.lean`](../Perm/Itinerary.lean), and
[`Perm/Routes.lean`](../Perm/Routes.lean) organize the 120 collision-free
states into six 20-cycles of vacancy motion, count exactly 16 two-step
collision-mediated return paths per collision-free state, and bound
$\lVert B u \rVert^2 \le 16 \lVert u \rVert^2$ for $B = R A P$.
[`Perm/Orbit.lean`](../Perm/Orbit.lean) and
[`Perm/Circle20.lean`](../Perm/Circle20.lean) split $u = P z = u_0 + u_1$ into
its 20-cycle average and remainder, proving
$-\langle u, A u \rangle \ge -2 \lVert u \rVert^2 + \tfrac{9}{100} \lVert u_1 \rVert^2$
from $D_{\mathrm{disp}}(2\pi/20) > 9/100$.
[`Perm/Orders.lean`](../Perm/Orders.lean) proves $u_0 = 0$ in the $K = 2$ and
$K = -6$ sectors, while [`Perm/Compression.lean`](../Perm/Compression.lean)
proves the exact compressed norm $\lVert B u_0 \rVert^2 = (4 - 2a) \lVert u_0 \rVert^2$
for $K = a \neq 6$. Completing the square on the colliding component
($\lVert A \rVert \le 8$, leaving $992 \lVert R z \rVert^2$ in
[`Perm/Schur.lean`](../Perm/Schur.lean)) gives

$$
H(1000, z) \ge -2 \lVert u \rVert^2 + \frac{9}{100} \lVert u_1 \rVert^2 - \frac{\lVert B u \rVert^2}{992},
$$

yielding exact rational lower bounds $-197/100$ for $K \in \{2, -6\}$ and
$-20059/10000$ for $K = 0$ (with cycle-averaged upper bound $\le -2$), while
[`Perm/Young4.lean`](../Perm/Young4.lean) constructs a nonzero cycle-averaged
vector $u$ in $K = -2$ whose first-order dressed trial state $u + B u / 1000$
achieves Rayleigh quotient $(-2 - 8/1000 + 64/1000^2)/(1 + 8/1000^2) = -27888/13889 < -2006/1000$.
[`Perm/Inversion.lean`](../Perm/Inversion.lean) combines these inequalities to
establish `LSM.BH.three_rows`.
