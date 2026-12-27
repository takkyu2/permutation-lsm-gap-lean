module

public import Perm.RawWinding

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable (H : Hopping V A) (p f : V → ℝ) (d : A → ℝ)

variable {H p f d} (hp : ∀ i, 0 < p i) (hm : ∑ i, p i^2 = 1) (hs : ∀ q, bil H p q = 0)
include hp hm hs

theorem lift_family {z : ℝ → V → ℂ} (hz : z 0 = 1) (hd : HasDerivAt z (imaginary f) 0)
    (hg : ∀ᶠ a in 𝓝 0, mass (network H p hp hm) (z a) = 1 ∧
      form (network H p hp hm) d a (z a) = band (network H p hp hm) d a) :
    follows H p d f := by
  have hb : HasDerivAt (fun a => lift p (z a)) (tangent p f) 0 :=
    hasDerivAt_pi.mpr fun i => (hasDerivAt_pi.mp hd i).const_mul (p i:ℂ)
  refine ⟨fun a => lift p (z a),?_,hb,?_,?_⟩
  · funext i; simp [lift,amp,hz]
  · rw [hb.deriv,tangent,mass_lift H hp hm]
    simp [metric,mass,network,imaginary]
  · filter_upwards [hg] with a ha
    have h1 := (mass_lift H hp hm (z a)).trans ha.1
    have ht := transform H hp hm hs d a (z a)
    rw [h1,mul_one,ha.2] at ht
    exact ⟨h1,(sub_eq_iff_eq_add'.mp ht).trans (E_eq H hp hm hs d a).symm⟩

omit hp hm hs in
theorem physical (H : Hopping V A) :
    ∃ p, (∀ i, 0 < p i) ∧ sqMass (amp p) = 1 ∧ energy H 0 0 (amp p) = E₀ H ∧
      (∀ z, energy H 0 0 z = E₀ H * sqMass z → ∃ c : ℂ, z = c • amp p) ∧
      ∀ d, ContDiffAt ℝ 2 (E H d) 0 ∧ ∃ f, follows H p d f ∧
      (∑ i, p i^2 * f i) = 0 ∧ bend H d = 2 * price H p d f ∧
      ∀ g, price H p d f ≤ price H p d g := by
  obtain ⟨p,hp,hm,he,hs⟩ := perron H
  refine ⟨p,hp,(amp_mass _).trans hm,he,simple H hp hm hs,fun d => ?_⟩
  obtain ⟨f,z,ha,hc,hmin,hz,hd,_,hg⟩ := metric_exact (network H p hp hm) d
  exact ⟨physical_smooth H hp hm hs d,f,lift_family hp hm hs hz hd hg,ha,
    (bend_eq H hp hm hs d).trans hc,hmin⟩

end LSM.Raw
