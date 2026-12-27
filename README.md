# Permutation-Sector Spectral Gaps in Quantum Lattice Systems

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves 59
nonperturbative theorems on excitation gaps beyond the totally symmetric
bosonic sector of quantum lattice systems, covering four interconnected themes:

1. **Structure-factor Lieb–Schultz–Mattis bounds with density-coupled baths:**
   projection onto the standard permutation sector $[N - 1, 1]$ via the
   Reynolds projector $Q_i = P_{\mathrm{Stab}(i)} - P_{\mathrm{B}}$, exact
   two-orientation $f$-sum identity, gap upper bounds for nearest-neighbor
   lattice hopping coupled to arbitrary density-sensitive baths (including
   approximate symmetric ground sequences along filters), and an explicit
   18-state real two-particle doublet showing that averaging $+q$ and $-q$ is
   genuinely necessary under ground-state degeneracy.
2. **Finite-graph twist curvature, dressed projection weight, and two-color
   winding bounds:** $C^2$ regularity and exact variational formula for the
   true ground-state twist curvature $a = E''(0)$ on any finite connected
   configuration graph with positive individual transition rates, the
   unweighted two-color winding bound $\Delta_C(k\ell) \le k^2 E_C''(0) / 2$
   (including bosonic states) and a counterexample showing positivity of each
   individual transition rate cannot be relaxed to summed rates, and the
   dressed standard-sector inequality
   $p_{\mathrm{d}} \Delta_{\mathrm{st}} \le k^2 a / 2$ together with quantum
   metric lower bounds on $\sqrt{p_{\mathrm{d}}}$.
3. **Three translation-invariant lattice counterexamples to curvature-only
   bounds and ground-state geometry criteria:** an analytically solved
   vacancy/cut seat family proving that no predicate of the structure factor,
   quantum metric, twist curvature, and entire ground-state twist branch can
   decide either a fixed-constant bound or ratio boundedness; a fixed-rate
   movable obstacle model at arbitrary positive density $\rho > 0$ with
   $a \to 0$ and $\liminf L^2 \Delta_{\mathrm{ns}} \ge \pi^2 t$; and an
   auxiliary-free pure-boson ring of $N = L \ge 122$ particles with standard
   unit hopping and a purely occupation-dependent many-body potential obeying
   $S \le 3$, $\limsup L a \le 2$, and $\liminf L^2 \Delta_{\mathrm{ns}} \ge \pi^2$.
4. **Exact ordering and reversal of the lowest non-symmetric representation:**
   self-contained irreducibility and equivalence of the two-row harmonic models
   $[N - 1, 1]$ and $[N - 2, 2]$ for every $N \ge 4$, exact crossing boundary
   $2J(1 - \cos(2\pi/N)) = (N - 2)\varepsilon$ in the $N$-site ring-exchange
   model with strict exclusion of all other non-symmetric irreps, and exact
   reversal in the four-particle five-site repulsive Bose–Hubbard ring (all 625
   configurations), where the lowest non-symmetric sector shifts from $[3, 1]$
   at $U = 0$ to the three-row representation $[2, 1, 1]$ at $U = 1000$.

[Independent specification](Challenge.lean) · [59 theorem proofs](Solution.lean) · [Proof roadmap](docs/Proof.md) · [Verification and reproduction](docs/Verification.md) · [Comparator targets](comparator.json)

## Conventions and variational infima

Throughout this formalization, variational sector infima are defined via
`LSM.bottom W B P = sInf {r | ∃ x, P x ∧ 0 < W x ∧ B x / W x = r}` over
strictly positive-norm vectors in the predicate `P`. For a real-valued `sInf`,
an empty sector is not interpreted as a physical spectral gap: theorems that
assert equality between two sector infima (`LSM.multiplicity`,
`LSM.Raw.single_label`, `LSM.Raw.tagged_sector`) carry explicit nonemptiness
hypotheses, while in `LSM.Raw.dressed_twist` an empty standard sector forces
the dressed projection weight $p_{\mathrm{d}} = 0$ so the product bound
$p_{\mathrm{d}} \Delta_{\mathrm{st}} \le k^2 a / 2$ holds vacuously. Twists
are parameterized per unit length ($A = \theta / L$, $k = 2\pi / L$), and
every twist derivative $E''(0)$ is taken at **fixed finite volume** before any
large-system limit along $n \to \infty$.

## 1. Standard-sector projection, density-coupled baths, and degenerate real doublets

Fix a finite label set $I$ ($N = \lvert I \rvert$) acting unitarily on a
complex inner product space $E$ (which may be a common invariant domain
equipped with its physical inner product; no completeness or finite-dimensional
assumption is made). Write $P_{\mathrm{B}}$ for the full symmetric-group
average (`LSM.boson`), $P_{\mathrm{Stab}(i)}$ for the stabilizer average fixing
label $i$ (`LSM.marked`), and $Q_i = P_{\mathrm{Stab}(i)} - P_{\mathrm{B}}$
(`LSM.Q`). The non-symmetric subspace is $\ker P_{\mathrm{B}}$ (`LSM.ns`),
the tagged standard subspace is $\mathrm{ran}\thinspace Q_i$ (`LSM.st`), and
the full standard isotypic subspace (`LSM.standard`) is the span of all
equivariant zero-sum families $\{V_j\}_{j \in I}$ with unrestricted
multiplicity.

For a ground-energy-shifted nonnegative symmetric linear Hamiltonian $H$ with a
normalized symmetric ground vector $\Omega$ (`LSM.Ground`, assuming neither
simplicity nor reality of $\Omega$) and pairwise commuting equivariant
unitaries $U_j$ obeying nearest-neighbor phase commutation with adjoint
one-particle hopping operators $T_j, B_j$ and commuting remainder $D$
(`LSM.Nearest`, with no sign assumption on the hopping amplitude), let
$S(q) = \lVert \sum_j U_j \Omega \rVert^2 / N$ (`LSM.sf`) and
$\kappa_x = N^{-1} \sum_j \mathrm{Re}\thinspace\langle \Omega, (T_j + B_j) \Omega \rangle$
(`LSM.kappa`). In [`LSM.reynolds`](Challenge.lean#L80),
[`LSM.structure_factor`](Challenge.lean#L84),
[`LSM.multiplicity`](Challenge.lean#L90),
[`LSM.two_directions`](Challenge.lean#L95), and
[`LSM.nearest`](Challenge.lean#L102), we prove that $Q_i$ is an orthogonal
projection commuting with $H$, that $\Delta_{\mathrm{st}, i} = \Delta_{\mathrm{st}}$
on the entire standard isotypic subspace whenever $N > 1$ and the tagged sector
is nonempty, and that for every equivariant zero-sum weight vector $\chi$,
averaging $+q$ and $-q$ gives the exact $f$-sum identity and, whenever
$S(q) < N$ (which automatically forces $N \ge 2$),

$$
\lVert Q_i U_i \Omega \rVert^2 = 1 - \frac{S(q)}{N},
\qquad
\Delta_{\mathrm{ns}} \le \Delta_{\mathrm{st}}
  \le \frac{N - 1}{N - S(q)} (1 - \cos q)\thinspace \kappa_x.
$$

The norm identity holds even when $S(q) = N$; the division requires $S(q) < N$.

In `LSM.Bath`, configurations $x : I \to \mathbb{Z}/L\mathbb{Z}$ carry an
arbitrary complex bath space $F$ on which particle relabeling acts trivially
and the diagonal term is any occupation-dependent symmetric linear operator
$W(n(x))$ with arbitrary real hopping $t \in \mathbb{R}$.
[`LSM.Bath.density_bath`](Challenge.lean#L180) instantiates the full
standard-sector bound for an exact symmetric ground state, and
[`LSM.Bath.threshold`](Challenge.lean#L194) extends it at fixed volume $L$ to
any net of normalized symmetric vectors $z_\alpha$ along a nontrivial filter
satisfying $\lVert H z_\alpha \rVert \to 0$, $S(z_\alpha) \to S < N$, and
$\kappa_x(z_\alpha) \to \kappa$ (without assuming that such a net exists in an
arbitrary infinite bath).

To show that two-orientation averaging ($+q$ and $-q$) is genuinely needed
even for real Hamiltonians when the ground space is degenerate,
[`LSM.Doublet.real_symmetries`](Challenge.lean#L234) and
[`LSM.Doublet.degenerate_ground`](Challenge.lean#L242) analyze an exact
18-state two-particle three-site ring coupled to a shared two-level system at
unit hopping and coupling. With antiunitary real structure $J$ commuting with
$H$, a real root $s \in [1/2, 1]$ of
$P(s) = (s(s + 3) - 2)((s + 6)^2 - 2) - s(s + 6)$ yields two orthogonal
bosonic ground states $z, Jz$ with $H(s) \ge 0$ globally and strict directional
asymmetry $M_+ = \langle F_+ z, H F_+ z \rangle < M_- = \langle F_- z, H F_- z \rangle$
(while any $J$-invariant state satisfies $M_+ = M_-$).

## 2. Finite-graph twist curvature, two-color winding LSM, and dressed weight

In `LSM.Raw`, a `Hopping V A` structure specifies a finite nonempty vertex set
$V$, a finite set of oriented physical transitions $e : u_e \to v_e$ with
strictly positive rates $t_e > 0$, an arbitrary real diagonal potential $D$,
and undirected graph connectivity. Under a per-length flux $A$ with edge displacements $d_e \in \mathbb{R}$,

$$
\mathcal{H}_A(z) = \sum_v D_v \lvert z_v \rvert^2 - 2 \sum_e t_e \mathrm{Re}(\bar{z}_{u_e} e^{i A d_e} z_{v_e}),
$$

and $E(A)$ is the global Rayleigh minimum.
[`LSM.Raw.curvature_formula`](Challenge.lean#L322) proves from first principles
(without assuming differentiability or Perron–Frobenius eigenvectors) that
$E(0)$ is attained by a unique positive normalized ground state $p > 0$, that
$E(A)$ is $C^2$ at $A = 0$, and that

$$
a = E''(0) = 2 \min_{f : V \to \mathbb{R}} \sum_{e} t_e p_{u_e} p_{v_e} (d_e + f_{v_e} - f_{u_e})^2,
$$

with a unique minimizer $f$ satisfying $\sum_v p_v^2 f_v = 0$ and realized as
the parallel-transport ground-state tangent $\dot{\Omega}(0) = i f p$ with
quantum metric $g_{AA} = \sum_v p_v^2 f_v^2$.

Two contrasting sector bounds follow:

- **Two-color winding LSM bound (unweighted, bosonic states included):**
  Under [`LSM.Raw.Winding`](Challenge.lean#L298) for a color subset $C \subseteq I$
  of size $\ell = \lvert C \rvert$ and translation $T$ shifting each lifted
  coordinate by $1 \pmod{L}$, [`LSM.Raw.winding_lsm`](Challenge.lean#L332)
  proves that the energy gap in the two-color sector at momentum $k\ell$ obeys
  $\Delta_C(k\ell) \le k^2 E_C''(0) / 2$, with $\Delta_C(k\ell) = 0$ if
  $L \mid \ell$ and $\Delta_C(k\ell) > 0$ otherwise.
  [`LSM.Raw.boson_scope`](Challenge.lean#L341),
  [`LSM.Raw.all_labels`](Challenge.lean#L345), and
  [`LSM.Raw.single_label`](Challenge.lean#L359) show that this sector always
  contains totally symmetric states of momentum $k\ell$, reduces to the purely
  bosonic momentum sector when $C = I$, and equals
  $\min(\Delta_{\mathrm{B}}(q), \Delta_{\mathrm{st}, i}(q))$ when $C = \{i\}$
  and both sectors are nonempty. Furthermore,
  [`LSM.Signed.path_signs`](Challenge.lean#L430) proves that positivity of each
  individual transition rate $t_e > 0$ is sharp: combining forward displacement
  $1$ and backward displacement $1 - L$ with net positive zero-flux rate yields
  $E''(0) = 0$ and strictly positive gap
  $(1 - (1 - L)^{-2}) \cdot 2(1 - \cos k) > 0$ at momentum $k$ for every $L \ge 3$.
- **Dressed standard-sector bound (weighted by $p_{\mathrm{d}}$):**
  Under equivariant one-particle twists (`LSM.Raw.Tagged`, requiring no
  translation symmetry), [`LSM.Raw.tagged_sector`](Challenge.lean#L392) and
  [`LSM.Raw.dressed_twist`](Challenge.lean#L398) show that for the dressed
  phase factors $V_i = e^{ik(x_i + f_i)}$ and dressed standard projection
  weight $p_{\mathrm{d}} = \lVert Q_i (p V_i) \rVert^2 = 1 - \lVert p \cdot N^{-1} \sum_j V_j \rVert^2$,

$$
p_{\mathrm{d}} \Delta_{\mathrm{st}} \le \frac{1}{2} k^2 a,
\qquad
\sqrt{p_{\mathrm{d}}} \ge \max\bigl\{0,\thinspace \sqrt{p_{\mathrm{bare}}} - \lvert k \rvert \sqrt{g_{AA}}\bigr\},
$$

  with the same lower bound holding when $f_i$ is replaced by the centered
  phase $f_i - N^{-1} \sum_j f_j$.

## 3. Translation-invariant counterexamples to curvature-only bounds and metric tests

In all three families below, $E''(0)$ is differentiated at fixed finite $(N, L)$
before taking $n \to \infty$, and the tagged standard gap equals the full
standard-sector gap (`LSM.Seat.standard_floor`, `LSM.Block.all_copies`,
`LSM.Pure.arc_bound`).

| Model family | Equal-time and twist observables | Gap vs. curvature |
| --- | --- | --- |
| **Vacancy/cut seat model** (`LSM.Seat`, fixed $d \ge 0$, $N = n + 2$, $L = N + d$) | Uniform one-body density; $S = 1/N$ ($d = 1$) or $S = 0$ ($d = 0$); $g_{AA} = (N^2 - 1)/12$; $p_{\mathrm{d}} = 0$ identically | For $J, v > 0$, $\Delta_{\mathrm{st}} = 2J(1 - \cos(\pi/N))$, $a = 2v$, and $\Delta_{\mathrm{st}} / (k^2 a / 2) \to J / (4v)$ |
| **Movable local obstacle** (`LSM.Block`, fixed $t, v > 0$, $M = L - 1 \to \infty$, $N/L \to \rho > 0$) | Uniform one-body density; $S = 1 + (N - 1)/M^2 \to 1$ | $0 \le a \le 2t(M - 1)/(NM) \to 0$; for all non-symmetric states, $\Delta_{\mathrm{ns}} \ge 2t(1 - \cos(\pi/M))$ and $\liminf L^2 \Delta_{\mathrm{st}} \ge \pi^2 t$ |
| **Pure-boson density-interaction ring** (`LSM.Pure`, $N = L = n + 122$, unit hopping, no auxiliary coordinates) | Uniform one-body density; covering-arc mixture of width $w = \lceil \sqrt{L} \rceil$ and weight $\eta = e^{-w}$; $S \le 3$ | $a \to 0$, $\limsup L a \le 2$; for all non-symmetric states, $\Delta_{\mathrm{ns}} \ge \min\{2(1 - \cos(\pi/M)),\thinspace 2(1 - \cos(2\pi/L))\} \ge 2(1 - \cos(\pi/L))$ and $\liminf L^2 \Delta_{\mathrm{st}} \ge \pi^2$ |

In [`LSM.Seat.twist_family`](Challenge.lean#L496) through
[`LSM.Seat.no_ratio_test`](Challenge.lean#L552), the ground-state data tuple
`Seat.data d J v` records at every size $n$ the structure factor $S$, the
quantum metric $g_{AA}$, the twist curvature $a$, and the entire ground-state
branch $(\Omega(A), E(A))$ on $\lvert A \rvert < k/2$ (with $\Omega(A)$
normalized under the uniform probability measure). Because `Seat.data` is
strictly independent of $J > 0$ (`LSM.Seat.indistinguishable`), **no predicate**
of this data can decide either a fixed-constant bound
$\Delta_{\mathrm{st}} \le C k^2 a / 2 + o(L^{-2})$ at fixed $v = 1$
(`LSM.Seat.no_metric_test`) or eventual boundedness of
$\Delta_{\mathrm{st}} / (k^2 a / 2)$ at common rate $v_n = 1/N$
(`LSM.Seat.rate_separation`, `LSM.Seat.no_ratio_test`).

In both [`LSM.Block.positive_density`](Challenge.lean#L638) (for any fixed
$t, v, \rho > 0$ and any sequence $M_j \to \infty$ with $N_j / (M_j + 1) \to \rho$,
as well as [`LSM.Block.fixed_density`](Challenge.lean#L665)) and
[`LSM.Pure.particle_limit`](Challenge.lean#L741), a **single fixed sequence of
Hamiltonians** violates $B k^2 a / 2 + \varepsilon_L \ge \Delta_{\mathrm{st}}$
for every real constant $B \in \mathbb{R}$ and every sequence
$\varepsilon_L = o(L^{-2})$ at all sufficiently large sizes. Note that in
`LSM.Pure`, the purely occupation-dependent many-body potential
(`LSM.Pure.density_potential`) varies with system size $L$; no counterexample
with a fixed finite-range two-body interaction is claimed.

## 4. Exact representation crossing and Bose–Hubbard sector reversal

**Unit-occupancy $N$-site ring exchange ($N \ge 4$).** In `LSM.Ring`,
$p \in S_N$ assigns each particle label to a ring site, with collective
one-step rotation rate $J > 0$ and all-to-all pair exchange rate
$\varepsilon > 0$ (proved equal to the physical site-transposition exchange in
[`LSM.Ring.site_hamiltonian`](Challenge.lean#L896)). Without assuming the
general classification of $S_N$ irreducible representations,
[`LSM.Ring.irreducible_rows`](Challenge.lean#L882)–[`LSM.Ring.full_eigenspaces`](Challenge.lean#L900)
construct explicit column-difference generators for $[N - 1, 1]$ and
$[N - 2, 2]$, prove irreducibility and equivalence of all two-row harmonic
copies, and identify both sectors with the complete eigenspaces of the
transposition Laplacian at eigenvalues $N$ and $2(N - 1)$.
[`LSM.Ring.crossing`](Challenge.lean#L914) and
[`LSM.Ring.strict_exclusion`](Challenge.lean#L922) then prove

$$
\Delta_{\mathrm{ns}} = \min\Bigl\{N\varepsilon + 2J\bigl(1 - \cos(2\pi/N)\bigr),\thinspace 2(N - 1)\varepsilon\Bigr\},
$$

with exact crossing boundary $2J(1 - \cos(2\pi/N)) = (N - 2)\varepsilon$
between $[N - 1, 1]$ and $[N - 2, 2]$ and strict exclusion of every other
non-symmetric invariant subspace above $2(N - 1)\varepsilon$. At $N = 4$,
[`LSM.Ring.four_site_switch`](Challenge.lean#L927) and
[`LSM.Ring.five_floors`](Challenge.lean#L938) determine the switch across
$J = 1/2, 1, 3$ ($\varepsilon = 1$) and all five $S_4$ sector floors
$0, 10, 6, 8, 24$ at $J = 3, \varepsilon = 1$.

**Four-particle five-site repulsive Bose–Hubbard ring.** In `LSM.BH`, four
particles hop with amplitude $t = 1$ on all $5^4 = 625$ configurations of a
five-site ring with on-site interaction
$U \sum_{x \in \mathbb{Z}/5\mathbb{Z}} \binom{n_x}{2}$
([`LSM.BH.onsite_pairs`](Challenge.lean#L945)). For every finite $U \in \mathbb{R}$,
[`LSM.BH.symmetric_ground`](Challenge.lean#L796) and
[`LSM.BH.energy_reference`](Challenge.lean#L803) establish that the ground
state is unique, strictly positive, translation-invariant, and totally
symmetric ($E_{[4]}(U) < E_{\mathrm{ns}}(U)$, with $E_{[4]}(0) = -8$).
[`LSM.BH.character_table`](Challenge.lean#L806),
[`LSM.BH.orthogonal_projections`](Challenge.lean#L812),
[`LSM.BH.decomposition`](Challenge.lean#L816), and
[`LSM.BH.label_types`](Challenge.lean#L948) decompose $\mathbb{C}^{625}$ into
the five $S_4$ isotypic sectors across both collision-free and colliding orbits
via the central transposition sum $K$ (eigenvalues $6, 2, 0, -2, -6$). At
$U = 0$, [`LSM.BH.free_particles`](Challenge.lean#L822) confirms that the
standard sector $[3, 1]$ realizes the lowest non-symmetric energy
$-8 + 2(1 - \cos(2\pi/5))$. At $U = 1000$,
[`LSM.BH.three_rows`](Challenge.lean#L825) proves the strict absolute-energy
reversal

$$
E_{\mathrm{ns}} = E_{[2, 1, 1]} < -\frac{2006}{1000} < E_{[2, 2]} \le -2 < -\frac{198}{100} < \min\bigl\{E_{[3, 1]},\thinspace E_{[1^4]}\bigr\}.
$$

Subtracting the common ground energy $E_{[4]}(1000) < E_{\mathrm{ns}}(1000)$
yields the identical strict ordering of excitation gaps; uniqueness refers to
the lowest irreducible representation type $[2, 1, 1]$ rather than
non-degeneracy of eigenstates.

## Theorem navigation

| Group | Count | Independent specification | Proofs |
| --- | ---: | --- | --- |
| Reynolds projection, nearest-neighbor $f$-sum, density bath, degenerate doublet | 9 | [`LSM` / `Bath` / `Doublet`](Challenge.lean#L80) | [`Solution.lean`](Solution.lean#L24) |
| Graph curvature, two-color winding LSM, dressed twist, signed-path counterexample | 8 | [`Raw` / `Signed`](Challenge.lean#L322) | [`Solution.lean`](Solution.lean#L125) |
| Vacancy/cut seat family and impossibility of ground-state geometry tests | 9 | [`Seat`](Challenge.lean#L487) | [`Solution.lean`](Solution.lean#L209) |
| Fixed-rate movable obstacle model and positive-density limits | 10 | [`Block`](Challenge.lean#L618) | [`Solution.lean`](Solution.lean#L275) |
| Auxiliary-free pure-boson density-interaction ring | 4 | [`Pure`](Challenge.lean#L717) | [`Solution.lean`](Solution.lean#L347) |
| Unit-occupancy $N$-site ring exchange and two-row harmonic theory | 10 | [`Ring`](Challenge.lean#L882) | [`Solution.lean`](Solution.lean#L444) |
| Four-particle five-site repulsive Bose–Hubbard ring and orbit classification | 9 | [`BH`](Challenge.lean#L796) · [`onsite_pairs` / `label_types`](Challenge.lean#L945) | [`Solution.lean`](Solution.lean#L395) · [`Solution.lean`](Solution.lean#L506) |

## Verification summary and scope

All 59 targets were verified on `x86_64` Linux in Lean 4.36.0 / Mathlib
v4.36.0 in a single clean 442-second run (`./verify.sh`), using only Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
warnings in `Solution` and all 119 proof modules under `Perm/`, and accepted by
both `con-ron --jobs=2 --verified` (64,222 exported declarations) and Lean's
default kernel ([`checks/comparator.raw`](checks/comparator.raw),
[`checks/verification.log`](checks/verification.log)). An independent exact
rational Python script ([`scripts/finite.py`](scripts/finite.py), baseline
[`checks/finite.txt`](checks/finite.txt)) cross-checks the 18-state doublet,
$S_4$ character and ring floors, 625 configurations, six 20-cycles, 16 return
paths, and $U = 1000$ rational bounds; no Lean module reads its output.
Offline static integrity checks run without Lean via `python3 -B scripts/check.py`.
See [`docs/Verification.md`](docs/Verification.md) for full fingerprints and
Linux reproduction instructions.

**Scope boundaries:** Continuum differential operators, existence of twist
curvature after removing a bath or volume cutoff, equivalence of thermal and
zero-temperature curvatures, spectral weight of the main spin-flip peak, and
curvature counterexamples with fixed finite-range two-body interactions are not
claimed or formalized.
