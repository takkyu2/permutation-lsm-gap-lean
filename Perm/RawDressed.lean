module

public import Perm.RawGeometry

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : Hopping V A) (R : Relabel I V) (L : ℕ) (x : I → V → ℝ) (d : I → A → ℝ)

variable {H R L x d} {p : V → ℝ}
variable (hp : ∀ i, 0 < p i) (hm : ∑ i, p i^2 = 1) (hs : ∀ q, bil H p q = 0)

omit [Fintype V] [Nonempty V] in
theorem lift_tag {z : I → V → ℂ} (hz : ensemble R z) (h : ∀ s v, p (R s v) = p v) (i : I) :
    Gtag R i (lift p (active z i)) := by
  let y := fun j => lift p (z j)
  have he : ensemble R y := by
    intro s j
    funext v
    have hv := congrFun (hz s j) v
    simp only [y,lift,Function.comp_apply,h]
    rw [show z (s j) (R s v) = _ from hv]
  have ht : lift p (active z i) = active y i := by
    funext v
    simp only [active,lift,Pi.sub_apply,y,mean,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,← Finset.mul_sum]
    ring
  rw [ht]
  exact active_st he i

include hp hm hs in
theorem active_bound {z : I → V → ℂ} (hz : ensemble R z) (hh : ∀ s, moves H 0 0 (R s)) (i : I) :
    mass (network H p hp hm) (active z i) * energyGap H (Gtag R i) ≤
      plain (network H p hp hm) (z i) := by
  let G := network H p hp hm
  have hn : netSym G R := fun s => carry hp hm hs (hh s)
  by_cases h0 : active z i = 0
  · simpa only [h0,mass,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
      Finset.sum_const_zero,zero_mul] using plain_nn G (z i)
  rw [mul_comm]
  refine (gap_trial H hp hm hs _ (lift_tag hz (fun s => invariant hp hm hs (hh s)) i)
    (mass_pos _ h0)).trans ?_
  exact (active_plain hn hz i).le.trans (sub_le_self _ (plain_nn _ _))

theorem dressed [Nonempty I] (h : Tagged H R L x d) :
    ∃ p f, (∀ v, 0 < p v) ∧ sqMass (amp p) = 1 ∧ energy H 0 0 (amp p) = E₀ H ∧
      (∀ s v, p (R s v) = p v) ∧ (∀ (s : Sym I) i v, f (s i) (R s v) = f i v) ∧
      ∀ i, (∑ v, p v^2 * f i v) = 0 ∧ follows H p (d i) (f i) ∧
        bend H (d i) = 2 * price H p (d i) (f i) ∧
        Gtag R i (lift p (active (waves L x f) i)) ∧
        sqMass (lift p (active (waves L x f) i)) = weight L x p f ∧
        weight L x p f * energyGap H (Gtag R i) ≤ k L ^ 2 * bend H (d i) / 2 ∧
        max 0 (Real.sqrt (weight L x p 0) - |k L| * Real.sqrt (metric p (f i))) ≤
          Real.sqrt (weight L x p f) ∧
        max 0 (Real.sqrt (weight L x p 0) - |k L| * Real.sqrt (metric p (centered f i))) ≤
          Real.sqrt (weight L x p f) := by
  obtain ⟨p,hp,hm,he,hs⟩ := perron H
  let G := network H p hp hm
  have ht : ParticleTwist G R L x d :=
    ⟨h.size,h.label,fun s j => carry hp hm hs (h.invariant s j),h.shift⟩
  obtain ⟨f,hf,ha⟩ := dressed_bound ht
  have hw := wave_cov ht hf
  have hp' (s : Sym I) := invariant hp hm hs (h.invariant s (Classical.arbitrary I))
  refine ⟨p,f,hp,(amp_mass _).trans hm,he,hp',hf,fun i => ?_⟩
  have hr (s : Sym I) := ignore_twist (h.invariant s i)
  obtain ⟨hac,hc,⟨z,hz,hd,_,hg⟩,_,hx,_,h1,h2⟩ := ha i
  have hw' (y : I → V → ℝ) : weight L x p y = LSM.weight G L x y := by
    rw [weight,mass_lift H hp hm]; rfl
  rw [bend_eq H hp hm hs,hw',hw',mass_lift H hp hm]
  refine ⟨hac,lift_family hp hm hs hz hd hg,hc,lift_tag hw (fun s => invariant hp hm hs (hr s)) i,
    hx,?_,h1,h2⟩
  rw [← hx]
  refine ((active_bound hp hm hs hw hr i).trans (wave_energy h.size (ht.lift i) (f i))).trans ?_
  rw [show curvature (network H p hp hm) (d i) = _ from hc]
  exact le_of_eq (by ring)

end LSM.Raw
