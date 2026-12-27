module

public import Perm.BlockFull
public import Perm.Lattice
public import Perm.Adjoint
public import Perm.SplitColor
public import Perm.SignedFail
public import Perm.SeatFull
public import Perm.LabelTypes
public import Perm.Seeds

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace LSM

section
variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {L : Labels I E} {H : E →ₗ[ℂ] E} {Ω : E} {V : I → E} {χ : I → ℂ}
  {U : I → Un E} {D : E →ₗ[ℂ] E} {T B : I → E →ₗ[ℂ] E} {q : ℝ}

theorem reynolds (L : Labels I E) (i : I) (x y : E) :
    Q L i (Q L i x) = Q L i x ∧ ⟪x,Q L i y⟫_ℂ = ⟪Q L i x,y⟫_ℂ ∧
    (Q L i x = x ↔ st L i x) ∧ Q L i x ∈ standard L :=
  ⟨Q_eq (Q_st L i x),Q_self L i x y,⟨fun h => h ▸ Q_st L i x,Q_eq⟩,st_subset (Q_st L i x)⟩

theorem structure_factor (hv : cov L V) (hV : ∀ i, ‖V i‖ = 1) (i : I) :
    Q L i (V i) = V i - mean V ∧ ‖Q L i (V i)‖^2 = 1 - sf V / Fintype.card I ∧
    ∀ χ : I → ℂ, ∑ j, χ j = 0 → 1 < Fintype.card I →
      Phi χ V ∈ standard L ∧
      ‖Phi χ V‖^2 = (∑ j, ‖χ j‖^2) * (Fintype.card I - sf V) / ((Fintype.card I:ℝ)-1) :=
  ⟨cov_Q hv i,cov_norm hv i (hV i),fun _ hχ hn => ⟨Phi_standard hv hχ,Phi_norm hv hV hχ hn⟩⟩

theorem multiplicity (h : Ground L H Ω) (i : I) (hc : 1 < Fintype.card I)
    (hne : ∃ x, st L i x ∧ 0 < ‖x‖^2) :
    gap H (st L i) = gap H (fun x => x ∈ standard L) ∧
    ∀ x, H (Q L i x) = Q L i (H x) ∧ en H (Q L i x) ≤ en H x :=
  ⟨full_standard h i hc hne,fun x => ⟨Q_comm h i x,en_proj_le h i x⟩⟩

theorem two_directions (h : Ground L H Ω) (a : Nearest H U D T B q)
    (u : ∀ (g : Sym I) i x, L.R g (U i x) = U (g i) (L.R g x))
    (hχ : ∑ i, χ i = 0) (hn : 1 < Fintype.card I) :
    (en H (Phi χ (fun i => U i Ω)) + en H (Phi (fun i => conj (χ i))
      (fun i => (U i).symm Ω))) / 2 =
      (∑ i, ‖χ i‖^2) * (1-Real.cos q) * kappa T B Ω :=
  Phi_fsum h a u hχ hn

theorem nearest (h : Ground L H Ω) (a : Nearest H U D T B q)
    (u : ∀ (g : Sym I) i x, L.R g (U i x) = U (g i) (L.R g x)) (i : I)
    (hs : sf (fun j => U j Ω) < Fintype.card I) :
    gap H (ns L) ≤ gap H (st L i) ∧
    gap H (st L i) ≤ ((Fintype.card I : ℝ) - 1) /
      (Fintype.card I - sf (fun j => U j Ω)) * (1 - Real.cos q) * kappa T B Ω :=
  nearest_bound h a u i hs

end

namespace Bath

open Function ZMod AddChar
variable {I F : Type} [Fintype I] [DecidableEq I] {L : ℕ} [NeZero L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {W : Coupling L F} {t : ℝ}

theorem density_bath (hn : 1 < Fintype.card I)
    (hW : ∀ n y z, ⟪W n y,z⟫_ℂ = ⟪y,W n z⟫_ℂ)
    (hp : ∀ z : Ket I L F, 0 ≤ en (ham W t) z) (Ω : Ket I L F)
    (h0 : ham W t Ω = 0) (hΩ : ‖Ω‖ = 1) (hs : ∀ (s : Sym I) x, Ω (x ∘ s) = Ω x)
    (i : I) (hq : sf (fun j => phase j Ω) < Fintype.card I) :
    ‖Q (labels I L F) i (phase i Ω)‖^2 =
        1 - sf (fun j => phase j Ω) / Fintype.card I ∧
    gap (ham W t) (st (labels I L F) i) =
        gap (ham W t) (fun y => y ∈ standard (labels I L F)) ∧
    gap (ham W t) (ns (labels I L F)) ≤ gap (ham W t) (st (labels I L F) i) ∧
    gap (ham W t) (st (labels I L F) i) ≤
      ((Fintype.card I:ℝ)-1) / (Fintype.card I - sf (fun j => phase j Ω)) *
      (1 - Real.cos (k L)) * kappa (hop t 1) (hop t (-1)) Ω :=
  lattice hn hW hp Ω h0 hΩ hs i hq

theorem threshold {α : Type} {l : Filter α} [l.NeBot]
    (hW : ∀ n y z, ⟪W n y,z⟫_ℂ = ⟪y,W n z⟫_ℂ)
    (hp : ∀ z : Ket I L F, 0 ≤ en (ham W t) z) (i : I) (z : α → Ket I L F)
    (hz : ∀ n, ‖z n‖ = 1) (sym : ∀ n (g : Sym I) x, z n (x ∘ g) = z n x)
    (h0 : Tendsto (fun n => ‖ham W t (z n)‖) l (𝓝 0)) {S κ : ℝ}
    (hS : Tendsto (fun n => sf (fun j => phase j (z n))) l (𝓝 S))
    (hk : Tendsto (fun n => kappa (hop t 1) (hop t (-1)) (z n)) l (𝓝 κ))
    (hs : S < Fintype.card I) :
    gap (ham W t) (ns (labels I L F)) ≤ gap (ham W t) (st (labels I L F) i) ∧
    gap (ham W t) (st (labels I L F) i) ≤
      ((Fintype.card I:ℝ)-1) / (Fintype.card I - S) * (1 - Real.cos (k L)) * κ :=
  lattice_limit hW hp i z hz sym h0 hS hk hs

end Bath

namespace Doublet

theorem real_symmetries (s : ℝ) (x y : Ket) (a : ℂ) (m : M) :
    bracket x (H s y) = bracket (H s x) y ∧ J (J x) = x ∧
    J (a • x + y) = conj a • J x + J y ∧ bracket (J x) (J y) = conj (bracket x y) ∧
    H s (J x) = J (H s x) ∧ H s (x ∘ swap) = H s x ∘ swap ∧
    J (probe m x) = probe (-m) (J x) ∧ V (U m x) = U m (V x) ∧ V (W m x) = W m (V x) ∧
    bracket x (probe m y) = bracket (probe (-m) x) y ∧ mass (probe m x) = mass (probe (-m) x) ∧
    (J x = x → energy s (probe m x) = energy s (probe (-m) x)) :=
  by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := real_model s x m
    exact ⟨hermitian s x y,h1,(antiunitary x y a).1,(antiunitary x y a).2,h2,h3,h4,h5,h6,
      probe_adjoint x y m,equal_weights x m,fun h => real_equal h m⟩

theorem degenerate_ground :
    ∃ (s : ℝ) (z : Ket), 1/2 ≤ s ∧ s ≤ 1 ∧ P s = 0 ∧
      mass z = 1 ∧ mass (J z) = 1 ∧ z ∘ swap = z ∧ J z ∘ swap = J z ∧
      (∑ x, conj (z x) * J z x) = 0 ∧ H s z = 0 ∧ H s (J z) = 0 ∧
      (∀ y, 0 ≤ energy s y) ∧ energy s (probe 1 z) < energy s (probe 2 z) :=
  doublet

end Doublet

namespace Raw

variable {V A I : Type} [Fintype V] [Fintype A] [Nonempty V]

theorem curvature_formula (H : Hopping V A) :
    ∃ p, (∀ i, 0 < p i) ∧ sqMass (amp p) = 1 ∧ energy H 0 0 (amp p) = E₀ H ∧
      (∀ z, energy H 0 0 z = E₀ H * sqMass z → ∃ c : ℂ, z = c • amp p) ∧
      ∀ d, ContDiffAt ℝ 2 (E H d) 0 ∧ ∃ f, follows H p d f ∧
      (∑ i, p i^2 * f i) = 0 ∧ bend H d = 2 * price H p d f ∧
      ∀ g, price H p d f ≤ price H p d g :=
  physical H

variable {H : Hopping V A} {R : Relabel I V} {L : ℕ} {x : I → V → ℝ}
  {d : A → ℝ} {T : Sym V} {C : Finset I}

theorem winding_lsm (h : Winding H d L R T C x) :
    ContDiffAt ℝ 2 (E H d) 0 ∧
    energyGap H (twoColor R T C (k L * C.card)) ≤ k L ^ 2 * bend H d / 2 ∧
    (L ∣ C.card → energyGap H (twoColor R T C (k L * C.card)) = 0) ∧
    (¬L ∣ C.card → 0 < energyGap H (twoColor R T C (k L * C.card))) :=
  scope h

section
omit [Fintype V] [Nonempty V]

theorem boson_scope (p : ℝ) (z : V → ℂ) (C : Finset I) (R : Relabel I V) (T : Sym V)
    (hs : ∀ s v, z (R s v) = z v) (ht : ∀ v, z (T v) = cis p * z v) :
    twoColor R T C p z :=
  symmetric_included hs ht

theorem all_labels [Fintype I] (R : Relabel I V) (T : Sym V) (q : ℝ) (z : V → ℂ) :
    twoColor R T Finset.univ q z ↔
    (∀ s i, z (R s i) = z i) ∧ ∀ i, z (T i) = cis q * z i :=
  all_boson R T q z

end
variable [Fintype I] [DecidableEq I]

variable {i : I} {q : ℝ}

theorem single_label (h : ∀ s, moves H 0 0 (R s)) (hc : ∀ s v, R s (T v) = T (R s v))
    (hb : ∃ z, Bmom R T q z ∧ z ≠ 0) (hs : ∃ z, Smom R T i q z ∧ z ≠ 0) :
    energyGap H (twoColor R T {i} q) =
      min (energyGap H (Bmom R T q)) (energyGap H (Smom R T i q)) :=
  min_color h hc hb hs

theorem tagged_sector (h : ∀ s, moves H 0 0 (R s)) (hn : 1 < Fintype.card I)
    (i : I) (hne : ∃ z, Gtag R i z ∧ z ≠ 0) :
    energyGap H (Gtag R i) = energyGap H (full R) :=
  full_bottom h hn i hne

variable {d : I → A → ℝ}

theorem dressed_twist (h : Tagged H R L x d) (hn : 1 < Fintype.card I) :
    ∃ p f, (∀ v, 0 < p v) ∧ sqMass (amp p) = 1 ∧ energy H 0 0 (amp p) = E₀ H ∧
      (∀ s v, p (R s v) = p v) ∧ (∀ (s : Sym I) i v, f (s i) (R s v) = f i v) ∧
      ∀ i, (∑ v, p v^2 * f i v) = 0 ∧ follows H p (d i) (f i) ∧
        bend H (d i) = 2 * price H p (d i) (f i) ∧
        Q (labels R) i (pack (lift p (waves L x f i))) = pack (lift p (active (waves L x f) i)) ∧
        Gtag R i (lift p (active (waves L x f) i)) ∧
        sqMass (lift p (active (waves L x f) i)) = weight L x p f ∧
        weight L x p f * energyGap H (full R) ≤ k L ^ 2 * bend H (d i) / 2 ∧
        max 0 (Real.sqrt (weight L x p 0) - |k L| * Real.sqrt (metric p (f i))) ≤
          Real.sqrt (weight L x p f) ∧
        max 0 (Real.sqrt (weight L x p 0) - |k L| * Real.sqrt (metric p (centered f i))) ≤
          Real.sqrt (weight L x p f) :=
  dressed_complete h hn

end Raw

namespace Signed

variable {N : ℕ} [NeZero N]

theorem path_signs (hn : 3 ≤ N) :
    0 < loss N ∧ 0 < 1-loss N ∧
    (∀ z : ZMod N → ℂ, H 0 z = (1-loss N) * Cyclic.cost 0 z) ∧
    ContDiffAt ℝ 2 (E N) 0 ∧ E N 0 = 0 ∧ deriv (deriv (E N)) 0 = 0 ∧
    gap N = (1-loss N) * dispersion (k N) ∧ 0 < gap N :=
  resolved hn

end Signed

namespace Seat

open ZMod AddChar
variable {N L : ℕ} [NeZero N] [NeZero L]

theorem standard_floor (hn : 1 < N) (L : ℕ) [NeZero L] (i : ZMod N)
    {J v : ℝ} (hj : 0 ≤ J) (hv : 0 ≤ v) :
    gap L i J v = bottom sqMass (H i J v 0) (Raw.full (action N L)) :=
  full_gap hn L i hj hv

theorem physical_symmetry (i : ZMod N) (J v a : ℝ) (x : Vec N L) (g : P N) :
    H i J v a (x ∘ shift) = H i J v a x ∧ H (g i) J v a (x ∘ rel g) = H i J v a x ∧
    (∀ z : Space N L, pos i (shift z) = pos i z + 1) ∧
    (tag i x ↔ (∀ z, ∑ s, x (rel s z) = 0) ∧ ∀ s : P N, s i = i → ∀ z, x (rel s z) = x z) :=
  ⟨(symmetries i J v a x g).1,(symmetries i J v a x g).2,position_shift i,tag_iff i x⟩

theorem twist_family (hn : 1 < N) (h : N ≤ L) (i : ZMod N) {J v a : ℝ}
    (hj : 0 < J) (hv : 0 < v) (ha : |a| < k L / 2) :
    gap L i J v = 2*J*(1-Real.cos (Real.pi/N)) ∧ E L i J v a = v * dispersion a ∧
    sqMass (Ω L i a) / Fintype.card (Space N L) = 1 ∧
    H i J v a (Ω L i a) = E L i J v a * sqMass (Ω L i a) ∧
    (∀ x, H i J v a x = E L i J v a * sqMass x → ∃ c : ℂ, x = c • Ω L i a) ∧
    deriv (deriv (E L i J v)) 0 = 2*v ∧ HasDerivAt (Ω L i) (tangent L i) 0 ∧
    (∑ z, conj (Ω L i 0 z) * deriv (Ω L i) 0 z) = 0 ∧ metricAA L i = ((N:ℝ)^2-1)/12 ∧
    (∀ z : Space N L, dressed i z - mean (fun j => dressed j z) = 0) ∧
    (∀ f : ZMod L → ℝ, (∑ z : Space N L, f (pos i z)) / Fintype.card (Space N L) = (∑ h, f h)/L) ∧
    structureFactor N (N+1) = 1/N ∧ structureFactor N N = 0 :=
  ⟨exact_gap hn i hj.le hv.le L,ground_band i hj.le hv.le ha.le,uniform_mass L i a,
   by rw [ground_band i hj.le hv.le ha.le,omega_energy],unique_ground i hj hv ha,
   exact_curvature i L hj.le hv.le,tangent_at L i,parallel_tangent L i,metric_exact L i,
   dressed_zero h i,uniform_position i,factors hn⟩

theorem asymptotic_ratio (d : ℕ) {J v : ℝ} (hj : 0 ≤ J) (hv : 0 < v) :
    Tendsto (fun n => ratio d n J v) atTop (𝓝 (J / (4*v))) :=
  ratio_limit d hj hv

theorem no_universal_bound (d : ℕ) (C : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∀ ε : ℕ → ℝ,
      Tendsto (fun n => (periodSize d n : ℝ)^2 * ε n) atTop (𝓝 0) →
      ∀ᶠ n in atTop, C * (k (periodSize d n))^2 * stiffness d n J 1 / 2 + ε n <
        delta d n J 1 :=
  no_constant d C

theorem indistinguishable (d : ℕ) {J J' v : ℕ → ℝ} (hj : ∀ n, 0 < J n) (hj' : ∀ n, 0 < J' n)
    (hv : ∀ n, 0 < v n) : data d J v = data d J' v :=
  same_data d hj hj' hv

theorem no_metric_test (d : ℕ) {C : ℝ} (hc : 0 < C) :
    ¬∃ P : Data d → Prop, ∀ J : ℝ, 0 < J →
      (P (data d (fun _ => J) (fun _ => 1)) ↔ upper d (fun _ => J) (fun _ => 1) C) :=
  no_fixed_test d hc

theorem rate_separation (d : ℕ) :
    Tendsto (fun n => ratio d n 1 (slow n)) atTop atTop ∧
    Tendsto (fun n => ratio d n (slow n) (slow n)) atTop (𝓝 (1/4)) :=
  slow_limits d

theorem no_ratio_test (d : ℕ) :
    ¬∃ P : Data d → Prop, ∀ J : ℕ → ℝ, (∀ n, 0 < J n) →
      (P (data d J slow) ↔ eventuallyBounded d J slow) :=
  no_bounded_test d

end Seat

namespace Block

open Function LSM.Fiber Relation ZMod AddChar
variable {N M : ℕ} [NeZero M]

variable {t v : ℝ}

theorem translation (i : Fin N) (s : Sym (Fin N)) (a : ℝ) (z : X N M → ℂ) :
    form0 t v i a (z ∘ shift N M) = form0 t v i a z ∧
    form0 t v i a (z ∘ rel N M s) = form0 t v (s i) a z ∧
    (∀ y : X N M, site i (shift N M y) = site i y + 1) ∧
    (∀ y : X N M, site (s i) (rel N M s y) = site i y) :=
  symmetry i s a z

theorem lifts (i : Fin N) (e : A N M) :
    ∃ m : ℤ, disp i e = pos i (stop e) - pos i (start e) + m * ((M+1:ℕ):ℝ) :=
  displacement i e

theorem connectivity (hm : 1 < M) (x y : X N M) : linked x y :=
  connected hm x y

theorem one_body (i : Fin N) (g : ZMod (M+1) → ℝ) :
    (∑ x : X N M, g (site i x)) / volume N M = (∑ h, g h) / ((M+1:ℕ):ℝ) :=
  uniform i g

theorem static_response (M N : ℕ) [NeZero M] [NeZero N] :
    structureFactor N M = 1 + ((N:ℝ)-1)/(M:ℝ)^2 :=
  structure_exact M N

theorem long_wavelength :
    Tendsto (fun n => structureFactor (size n) (m n)) atTop (𝓝 1) :=
  structure_limit

theorem positive_density {t v ρ : ℝ} (ht : 0 < t) (hv : 0 < v) (hr : 0 < ρ)
    (n m : ℕ → ℕ) [∀ j, NeZero (n j)] [∀ j, NeZero (m j)]
    (hm : Tendsto m atTop atTop)
    (hρ : Tendsto (fun j => (n j:ℝ)/((m j:ℝ)+1)) atTop (𝓝 ρ)) :
    Tendsto (fun j => structureFactor (n j) (m j)) atTop (𝓝 1) ∧
    Tendsto (fun j => bend0 (m j) t v (0 : Fin (n j))) atTop (𝓝 0) ∧
    (∀ c < Real.pi^2*t, ∀ᶠ j in atTop,
      c < ((m j:ℝ)+1)^2 * gap0 (m j) t v (0 : Fin (n j))) ∧
    ∀ (B : ℝ) (ε : ℕ → ℝ), Tendsto (fun j => ((m j:ℝ)+1)^2 * ε j) atTop (𝓝 0) →
    ∀ᶠ j in atTop, B*(k (m j+1))^2 * bend0 (m j) t v (0 : Fin (n j))/2 + ε j <
      gap0 (m j) t v (0 : Fin (n j)) :=
  any_density ht hv hr n m hm hρ

variable (ht : 0 < t) (hv : 0 < v)
include ht hv

theorem all_copies (hn : 1 < N) (hm : 1 < M) (i : Fin N) :
    gap0 M t v i = bottom mass0 (form0 t v i 0) (Raw.full (rel N M)) ∧
    ∀ z : X N M → ℂ, (mean fun s => z ∘ rel N M s) = 0 →
      t * dispersion (k (M+M)) * mass0 z ≤ form0 t v i 0 z :=
  stronger ht hv hn hm i

theorem finite_bounds (hn : 1 < N) (hm : 1 < M) (i : Fin N) :
    band0 M t v i 0 = 0 ∧ ContDiffAt ℝ 2 (band0 M t v i) 0 ∧
    (∀ z, form0 t v i 0 z = 0 ↔ ∀ x y : X N M, z x = z y) ∧
    (∃ z, Gtag (rel N M) i z ∧ z ≠ 0) ∧
    t * dispersion (k (M+M)) ≤ gap0 M t v i ∧
    0 ≤ bend0 M t v i ∧ bend0 M t v i ≤ 2*t*((M:ℝ)-1)/(N*M) :=
  block_bounds ht hv hn hm i

theorem fixed_density :
    Tendsto (fun n => bend0 (m n) t v (0 : Fin (size n))) atTop (𝓝 0) ∧
    (∀ c < Real.pi^2 * t, ∀ᶠ n in atTop,
      c < (size n:ℝ)^2 * gap0 (m n) t v (0 : Fin (size n))) ∧
    ∀ (C : ℝ) (ε : ℕ → ℝ), Tendsto (fun n => (size n:ℝ)^2 * ε n) atTop (𝓝 0) →
    ∀ᶠ n in atTop, C * (k (size n))^2 * bend0 (m n) t v (0 : Fin (size n)) / 2 + ε n <
      gap0 (m n) t v (0 : Fin (size n)) :=
  block_limit ht hv

end Block

namespace Pure

open Function ZMod AddChar Relation
variable {L : ℕ} [NeZero L]

theorem density_potential (M : ℕ) (η : ℝ) (b : ZMod L) (x y : X L)
    (s : Sym (Fin L)) (i : Fin L) (a : ℝ) (z : X L → ℂ) :
    let p := ψ M η (L := L)
    (density x = density y → potential p x = potential p y) ∧
    potential p (move b x) = potential p x ∧
    energy p i a (z ∘ move b) = energy p i a z ∧
    energy p i a (z ∘ rel L s) = energy p (s i) a z :=
  physical_symmetries M η b x y s i a z

theorem arc_bound (n : ℕ) (i : Fin (side n)) :
    let p := state n
    (w n-1)^2 < side n ∧ side n ≤ (w n)^2 ∧
    gap p i = bottom sqMass (energy p i 0) (Raw.full (rel (side n))) ∧
    ∀ z, meanZero z →
      min (dispersion (k (m n + m n))) (dispersion (k (side n))) * sqMass z ≤ energy p i 0 z :=
  ⟨(rounding n).1,(rounding n).2,gap_full (large n) i,
    all_nonsymmetric (length_ok n) (eta_pos n) (eta_le n) i⟩

theorem particle_model (n : ℕ) (i : Fin (side n)) :
    let p := state n
    (∀ x y : X (side n), linked x y) ∧ (∀ x, 0 < p x) ∧ sqMass (Raw.amp p) = 1 ∧
    E p i 0 = 0 ∧ energy p i 0 (Raw.amp p) = 0 ∧
    (∀ z, energy p i 0 z = 0 → ∃ c : ℂ, z = c • Raw.amp p) ∧ ContDiffAt ℝ 2 (E p i) 0 ∧
    (∀ f : ZMod (side n) → ℝ, (∑ x, p x^2 * f (x i)) = (∑ a, f a) / side n) ∧
    structureFactor p ≤ 3 ∧ (∃ z, Gtag (rel (side n)) i z ∧ z ≠ 0) ∧
    dispersion (k (side n + side n)) ≤ gap p i :=
  by
    obtain ⟨hp,hm,h0,h1,h2,h3⟩ := ground (length_ok n) (eta_pos n) (eta_le n) i
    refine ⟨connected,hp,hm,h0,h1,h2,h3,?_,structure_bounded n,exists_tag (large n) i,
      gap_bound (length_ok n) (eta_pos n) (eta_le n) (large n) i⟩
    intro f
    simp only [state,ψ_sq _ (eta_pos n) (eta_le n)]
    exact uniform (length_ok n) (η n) i f

theorem particle_limit :
    Tendsto side atTop atTop ∧ Tendsto C atTop (𝓝 0) ∧
    (∀ c > (2:ℝ), ∀ᶠ n in atTop, (side n:ℝ) * C n < c) ∧
    (∀ c < Real.pi^2, ∀ᶠ n in atTop, c < (side n:ℝ)^2 * Δ n) ∧
    ∀ (B : ℝ) (ε : ℕ → ℝ), Tendsto (fun n => (side n:ℝ)^2 * ε n) atTop (𝓝 0) →
      ∀ᶠ n in atTop, B * (k (side n))^2 * C n / 2 + ε n < Δ n :=
  ⟨side_top,curv_limit.1,curv_limit.2,lower_limit,failure⟩

end Pure

namespace BH

open Function

theorem symmetric_ground (U : ℝ) :
    ∃ p : X → ℝ, (∀ x, 0 < p x) ∧ (∀ (s : G) x, p (x ∘ s) = p x) ∧
      (∀ (a : Site) (x : X), p (fun i => a + x i) = p x) ∧
      sqMass (Raw.amp p) = 1 ∧ H U (Raw.amp p) = baseEnergy U ∧
      (∀ z, H U z = baseEnergy U * sqMass z → ∃ c : ℂ, z = c • Raw.amp p) ∧
      ∀ z, baseEnergy U * sqMass z ≤ H U z :=
  ground U

theorem energy_reference (U : ℝ) : level U 6 = baseEnergy U ∧ baseEnergy U < lowest U ∧
    baseEnergy 0 = -8 :=
  ⟨symmetric_level U,strict U,free_base⟩

theorem character_table (s : G) :
    character 0 s = 1 ∧ character 1 s = (fixed s:ℤ)-1 ∧
    character 2 s = (fixedTwo s:ℤ)-fixed s ∧
    character 3 s = (Equiv.Perm.sign s:ℤ) * character 1 s ∧
    character 4 s = (Equiv.Perm.sign s:ℤ) :=
  characters s

theorem orthogonal_projections (i j : Fin 5) (z : Vec) :
    ((∑ s, character i s * character j s) = if i = j then (24:ℤ) else 0) ∧
    proj i (proj j z) = if i = j then proj j z else 0 :=
  ⟨row_orth i j,proj_mul i j z⟩

theorem decomposition (z : Vec) (U : ℝ) :
    Fintype.card X = 625 ∧ (∑ j, proj j z) = z ∧ (proj 0 z = 0 ↔ ns z) ∧
    sqMass z = ∑ j, sqMass (proj j z) ∧ H U z = ∑ j, H U (proj j z) ∧
    ∀ j, eig (content j) (proj j z) ∧ (eig (content j) z ↔ proj j z = z) ∧
      ∃ y, eig (content j) y ∧ 0 < sqMass y :=
  ⟨by simp [X,I,Site,ZMod.card],complete z,proj_boson z,
   norm_sectors z,energy_sectors U z,fun j => ⟨proj_eig j z,projection j z,nonempty j⟩⟩

theorem free_particles :
    lowest 0 = -8 + dispersion (k 5) ∧ level 0 2 = -8 + dispersion (k 5) :=
  free_order

theorem three_rows :
    lowest 1000 = level 1000 (-2) ∧
    level 1000 (-2) < -2006/1000 ∧
    -2006/1000 < level 1000 0 ∧ level 1000 0 ≤ -2 ∧
    -198/100 < level 1000 2 ∧ -198/100 < level 1000 (-6) :=
  inversion

end BH

namespace Ring

variable {I : Type} [Fintype I] [DecidableEq I]

theorem irreducible_rows {m : ℕ} {z u : Wave I}
    (hz : twoRow m z) (hu : twoRow m u) (h0 : z ≠ 0) (h1 : u ≠ 0) :
    simpleOrbit z ∧ equivalent z u ∧
    ∀ T : Module.End ℂ (Wave I), intertwines T → twoRow m (T z) :=
  ⟨(equivalent_row hz hu h0 h1).1,(equivalent_row hz hu h0 h1).2,fun _ h => mapped hz h⟩

theorem row_models (z : Wave I) : (ST z ↔ twoRow 1 z) ∧ (Pair z ↔ twoRow 2 z) :=
  ⟨one_iff,pair_row⟩

theorem hook_generator {a b : I} (hab : a ≠ b) :
    hook a b ≠ 0 ∧ ST (hook a b) :=
  one_seed hab

theorem square_generator {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    square a b c d ≠ 0 ∧ Pair (square a b c d) :=
  pair_seed hab hac had hbc hbd hcd

theorem site_hamiltonian (c : Sym I) {J ε : ℝ} (hj : 0 < J) (he : 0 < ε) (z : Wave I) :
    H c J ε z = J * sqMass (left c z - z) + ε * siteExchange z ∧
    (H c J ε z = 0 ↔ ∀ p, z p = z 1) ∧ ∀ g, H c J ε (right g z) = H c J ε z :=
  ⟨site_identity c J ε z,only_constants hj he z,fun g => H_right c g J ε z⟩

theorem full_eigenspaces (hn : 4 ≤ Fintype.card I) (z : Wave I) :
    (z ∈ sector ST ↔ spectrum (Fintype.card I) z) ∧
    (z ∈ sector Pair ↔ spectrum (2*((Fintype.card I:ℝ)-1)) z) ∧
    stable (sector (ST (I := I))) ∧ stable (sector (Pair (I := I))) :=
  ⟨st_iff hn,pair_iff hn,stable_st,stable_pair⟩

variable {N : ℕ} [NeZero N] {J ε : ℝ}

theorem crossing (hn : 4 ≤ N) (hj : 0 < J) (he : 0 < ε) :
    floorAt N J ε (fun v => v ∈ sector ST) = level₁ N J ε ∧
    floorAt N J ε (fun v => v ∈ sector Pair) = level₂ N ε ∧
    floorAt N J ε NS = min (level₁ N J ε) (level₂ N ε) ∧
    (level₁ N J ε < level₂ N ε ↔ J * dispersion (k N) < ((N:ℝ)-2) * ε) ∧
    (level₁ N J ε = level₂ N ε ↔ J * dispersion (k N) = ((N:ℝ)-2) * ε) ∧
    (level₂ N ε < level₁ N J ε ↔ ((N:ℝ)-2) * ε < J * dispersion (k N)) :=
  ordering hn hj he

theorem strict_exclusion (hj : 0 < J) (he : 0 < ε) (W : Submodule ℂ (Wave (ZMod N)))
    (hs : stable W) (hn : ∀ z ∈ W, NS z) (hw : ∃ x ∈ W, x ≠ 0)
    (ho : ∀ z ∈ W, z ≠ 0 → ¬ ST z ∧ ¬ Pair z) :
    level₂ N ε < floorAt N J ε (fun v => v ∈ W) :=
  exclude_other hj he W hs hn hw ho

theorem four_site_switch :
    floorAt 4 3 1 (fun v => v ∈ sector ST) = 10 ∧
    floorAt 4 3 1 (fun v => v ∈ sector Pair) = 6 ∧
    floorAt 4 3 1 NS = 6 ∧ floorAt 4 (1/2) 1 NS = 5 ∧ floorAt 4 1 1 NS = 6 :=
  four_sites

open BH

theorem five_floors :
    low4 6 = 0 ∧ low4 2 = 10 ∧ low4 0 = 6 ∧ low4 (-2) = 8 ∧ low4 (-6) = 24 :=
  all_four

end Ring

namespace BH

theorem onsite_pairs (x : X) :
    hits x = ∑ a : Site, Nat.choose (∑ i, if x i = a then 1 else 0) 2 :=
  density_hits x

theorem label_types (z : Vec) :
    (eig 6 z ↔ ∀ x : X, ∀ g : G, z (x ∘ g) = z x) ∧
    (eig 2 z ↔ ∀ x : X, (fun g : G => z (x ∘ g)) ∈ Ring.sector Ring.ST) ∧
    (eig 0 z ↔ ∀ x : X, (fun g : G => z (x ∘ g)) ∈ Ring.sector Ring.Pair) ∧
    (eig (-2) z ↔ ∀ x : X,
      (fun g : G => (character 4 g : ℂ) * z (x ∘ g)) ∈ Ring.sector Ring.ST) ∧
    (eig (-6) z ↔ ∀ x : X, ∀ g : G, (character 4 g : ℂ) * z (x ∘ g) = z x) :=
  sectors z

end BH

end LSM
