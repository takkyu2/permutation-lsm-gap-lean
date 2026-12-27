module

public import Perm.RawBand

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable (H : Hopping V A)

variable {H} {d d' : A → ℝ} {s : Sym V} {p : V → ℝ}

omit [Nonempty V] [Fintype V] [Fintype A] in
theorem ignore_twist (h : moves H d d' s) : moves H 0 0 s := by
  obtain ⟨hD,r,hr⟩ := h
  refine ⟨hD,r,fun e => ?_⟩
  obtain ⟨ht,he|he⟩ := hr e
  · exact ⟨ht,Or.inl ⟨he.1,he.2.1,rfl⟩⟩
  · exact ⟨ht,Or.inr ⟨he.1,he.2.1,by simp⟩⟩

omit [Nonempty V] in
theorem symmetry (h : moves H d d' s) (z : V → ℂ) :
    energy H 0 0 (z ∘ s) = energy H 0 0 z := by
  obtain ⟨hd,r,hr⟩ := h
  simp only [energy,Function.comp_apply,zero_mul,cis_zero,one_mul]
  congr 1
  · exact Fintype.sum_equiv s _ _ fun i => by rw [hd]
  · refine Fintype.sum_equiv r _ _ fun e => ?_
    obtain ⟨ht,he|he⟩ := hr e
    · rw [ht,he.1,he.2.1]
    · rw [ht,he.1,he.2.1]
      simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring

variable (hp : ∀ i, 0 < p i) (hm : ∑ i, p i^2 = 1) (hs : ∀ q, bil H p q = 0)
include hp hm hs

theorem invariant (h : moves H d d' s) (i : V) : p (s i) = p i := by
  have hn : sqMass (amp p) = 1 := (amp_mass p).trans hm
  have hz : sqMass (amp p ∘ s) = 1 := (Equiv.sum_comp s (fun j => ‖amp p j‖^2)).trans hn
  have he : energy H 0 0 (amp p ∘ s) = E₀ H * sqMass (amp p ∘ s) := by
    rw [symmetry h,hz,← hn]
    exact sub_eq_zero.mp ((bil_sq H p).symm.trans (hs p))
  obtain ⟨c,hc⟩ := simple H hp hm hs _ he
  rw [hc,sqMass_smul,hn,mul_one] at hz
  have hcn : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  have hh := congrArg norm (congrFun hc i)
  simpa only [Function.comp_apply,amp,Pi.smul_apply,norm_smul,hcn,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (hp _)] using hh

theorem carry (h : moves H d d' s) : carries (network H p hp hm) d d' s := by
  have hv := invariant hp hm hs h
  obtain ⟨_,r,hr⟩ := h
  refine ⟨fun i => congrArg (· ^ 2) (hv i),r,fun e => ?_⟩
  obtain ⟨ht,he|he⟩ := hr e
  · exact ⟨by simp only [network,ht,he.1,he.2.1,hv],Or.inl he⟩
  · refine ⟨?_,Or.inr he⟩
    simp only [network,ht,he.1,he.2.1,hv]
    ring

end LSM.Raw
