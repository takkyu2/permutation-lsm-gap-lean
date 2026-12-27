module

public import Perm.Fsum

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

/-- One entry per physical undirected transition, with a chosen orientation.
The variables z are amplitudes divided by the positive ground state.
μ is its square, w is the hopping times the two endpoint amplitudes. -/
structure Net (V A : Type) [Fintype V] [Fintype A] where
  u : A → V
  v : A → V
  w : A → ℝ
  μ : V → ℝ
  wpos : ∀ e, 0 < w e
  mpos : ∀ i, 0 < μ i
  prob : ∑ i, μ i = 1
  connected : ∀ i j, Relation.EqvGen (fun x y => ∃ e, u e = x ∧ v e = y) i j

variable {V A : Type} [Fintype V] [Fintype A]
variable (G : Net V A) (d : A → ℝ)

def mass (z : V → ℂ) := ∑ i, G.μ i * ‖z i‖^2
def expect (z : V → ℂ) := ∑ i, (G.μ i : ℂ) * z i
def diff (a : ℝ) (z : V → ℂ) (e : A) := cis (a*d e) * z (G.v e) - z (G.u e)
def form (a : ℝ) (z : V → ℂ) := ∑ e, G.w e * ‖diff G d a z e‖^2
def band (a : ℝ) := bottom (mass G) (form G d a) (fun _ => True)
def curvature := deriv (deriv (band G d)) 0
def cost (f : V → ℝ) := ∑ e, G.w e * (d e + f (G.v e) - f (G.u e))^2
def anchored (f : V → ℝ) := (∑ i, G.μ i * f i) = 0
def metric (f : V → ℝ) := ∑ i, G.μ i * (f i)^2
def plain (z : V → ℂ) := ∑ e, G.w e * ‖z (G.v e) - z (G.u e)‖^2
def edge (a : ℝ) (z : V → ℂ) (e : A) (i : V) : ℂ :=
  (G.w e : ℂ) * ((if G.v e = i then conj (cis (a*d e)) else 0) -
    (if G.u e = i then 1 else 0)) * diff G d a z e
def lap (a : ℝ) (z : V → ℂ) (i : V) : ℂ := ∑ e, edge G d a z e i

end LSM
