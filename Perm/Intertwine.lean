module

public import Perm.Irreducible

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]
variable {S : Finset I} {z u : Wave I}

def transfer (z u : Wave I) : Module.End ℂ (Wave I) :=
  ∑ g : Sym I, (corr (right g z)).smulRight (right g u)

theorem transfer_apply (z u x : Wave I) :
    transfer z u x = ∑ g : Sym I, corr (right g z) x • right g u := by
  simp [transfer,LinearMap.sum_apply]

theorem corr_symm (x y : Wave I) : corr y x = conj (corr x y) := by
  simp [corr,mul_comm]

theorem corr_move (g : Sym I) (x y : Wave I) :
    corr (right g x) (right g y) = corr x y :=
  Equiv.sum_comp (Equiv.mulRight g) (fun p => conj (x p) * y p)

theorem equivariance (z u : Wave I) : intertwines (transfer z u) := by
  intro h x
  change transfer z u (right h x) = move h (transfer z u x)
  rw [transfer_apply,transfer_apply,map_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro g
  change move h (_ • right g u) = corr (right (h*g) z) (right h x) • right (h*g) u
  rw [map_smul,← right_twice,corr_move,← right_twice];rfl

theorem transfer_self (h0 : z ≠ 0) : corr z (transfer z z z) ≠ 0 := by
  rw [transfer_apply,map_sum]
  have hh (g : Sym I) : corr z (corr (right g z) z • right g z) =
      (↑(‖corr z (right g z)‖^2:ℝ):ℂ) := by
    rw [map_smul,smul_eq_mul,corr_symm z (right g z)]
    simp [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  simp_rw [hh]
  rw [← Complex.ofReal_sum]
  have hp : 0 < ∑ g : Sym I, ‖corr z (right g z)‖^2 := by
    apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨1,Finset.mem_univ _,by rw [right_one];exact pow_pos (norm_pos_iff.mpr (corr_zero h0)) _⟩
  exact_mod_cast hp.ne'

theorem transfer_ne (h0 : z ≠ 0) (hz : harmonic S z) (hf : fixedBy S z)
    (h1 : u ≠ 0) (hu : harmonic S u) (hh : fixedBy S u) :
    transfer z u z ≠ 0 := by
  have he : corr u u * corr z (transfer z z z) =
      corr z z * corr u (transfer z u z) := by
    rw [transfer_apply,transfer_apply,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm,
      correlation hz hf hf hu hh hh,mul_left_comm]
  intro ht
  rw [ht,map_zero,mul_zero] at he
  exact (mul_ne_zero (corr_zero h1) (transfer_self h0)) he

theorem matching (h0 : z ≠ 0) (hz : harmonic S z) (hf : fixedBy S z)
    (h1 : u ≠ 0) (hu : harmonic S u) (hh : fixedBy S u) :
    ∃ T : Module.End ℂ (Wave I), intertwines T ∧ T z = u := by
  have hv : fixedBy S (transfer z u z) := by
    intro g hg
    rw [← equivariance z u,hf g hg]
  have hm : transfer z u z ∈ orbitSpan u := by
    rw [transfer_apply]
    exact (orbitSpan u).sum_mem fun g _ => (orbitSpan u).smul_mem _ (orbit_mem u g)
  obtain ⟨c,hc⟩ := fixed_line h1 hu hh hv hm
  have hn : c ≠ 0 := by
    intro h; rw [h,zero_smul] at hc
    exact transfer_ne h0 hz hf h1 hu hh hc
  refine ⟨c⁻¹ • transfer z u,?_,?_⟩
  · intro g v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,equivariance z u];rfl
  · rw [LinearMap.smul_apply,hc,inv_smul_smul₀ hn]

end LSM.Ring
