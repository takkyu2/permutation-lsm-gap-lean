module

public import Perm.Intertwine

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]
variable {S : Finset I} {z u : Wave I}

omit [Fintype I] [DecidableEq I] in
theorem inverse_on {T P : Module.End ℂ (Wave I)} (ht : intertwines T) (hp : intertwines P)
    (hu : T z ∈ orbitSpan u) (he : P (T z) = z) :
    ∀ x ∈ orbitSpan z, T x ∈ orbitSpan u ∧ P (T x) = x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    change T (right g z) ∈ orbitSpan u ∧ P (T (right g z)) = _
    rw [ht,hp,he]
    exact ⟨orbit_stable u _ _ hu,rfl⟩
  | zero => simp
  | add x y _ _ h k => rw [map_add,map_add,h.2,k.2];exact ⟨(orbitSpan u).add_mem h.1 k.1,rfl⟩
  | smul c x _ h => rw [map_smul,map_smul,h.2];exact ⟨(orbitSpan u).smul_mem _ h.1,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem fixed_action (g : Sym I) (h : fixedBy S z) :
    fixedBy (S.map g.toEmbedding) (right g z) := by
  intro k hk
  have hs : holds S (g⁻¹*k*g) := by
    intro i hi
    have hm : k (g i) ∈ S.map g.toEmbedding := hk _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hm
    change g j = k (g i) at he
    change g.symm (k (g i)) ∈ S
    rwa [← he,g.symm_apply_apply]
  have ht := congrArg (right g) (h _ hs)
  rwa [right_twice,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,← right_twice] at ht

theorem equivalent_row {m : ℕ} (hz : twoRow m z) (hu : twoRow m u) (h0 : z ≠ 0) (h1 : u ≠ 0) :
    simpleOrbit z ∧ equivalent z u := by
  obtain ⟨S,hs,hf,hh⟩ := hz
  obtain ⟨V,hv,hg,hk⟩ := hu
  obtain ⟨g,he⟩ := Equiv.Perm.exists_map_finset_eq V S (hv.trans hs.symm)
  have ht := fixed_action g hg
  have he' := harmonic_action g hk
  rw [he] at ht he'
  have hn : right g u ≠ 0 := by
    intro h
    apply h1
    rw [← right_one u,← inv_mul_cancel g,← right_twice,h]
    rfl
  obtain ⟨T,hT,hz⟩ := matching h0 hh hf hn he' ht
  obtain ⟨P,hP,hy⟩ := matching hn he' ht h0 hh hf
  have hu : P u = right g⁻¹ z := by rw [← hy,← hP,right_twice,inv_mul_cancel,right_one]
  refine ⟨irreducible h0 hh hf,T,P,hT,hP,inverse_on hT hP ?_ ?_,inverse_on hP hT ?_ ?_⟩
  · rw [hz];exact orbit_mem _ _
  · rw [hz,hy]
  · rw [hu];exact orbit_mem _ _
  · rw [hu,hT,hz,right_twice,inv_mul_cancel,right_one]

omit [Fintype I] [DecidableEq I] in
theorem fixed_uses (h : fixedBy S z) : uses S z := by
  intro p q he
  have hh : holds S (p⁻¹*q) := by
    intro i hi
    change p.symm (q i) ∈ S
    rwa [← he i hi,p.symm_apply_apply]
  have ht := congrFun (h _ hh) p
  simpa [right,← mul_assoc] using ht.symm

theorem one_iff : ST z ↔ twoRow 1 z := by
  constructor
  · rintro ⟨hn,i,h⟩
    refine ⟨{i},by simp,?_,single_harmonic h hn⟩
    intro g hg
    have hh := Finset.mem_singleton.mp (hg i (by simp))
    funext p
    exact h (p*g) p (by simpa using congrArg p hh)
  · rintro ⟨S,hs,hf,hh⟩
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    exact ⟨harmonic_ns hh (i := i) (by simp),i,fixed_uses hf⟩

theorem pair_row : Pair z ↔ twoRow 2 z := by
  constructor
  · rintro ⟨i,j,hij,h,hh,he⟩
    refine ⟨{i,j},Finset.card_pair hij,?_,hh⟩
    intro g hg
    have h1 := hg i (by simp)
    have h2 := hg j (by simp)
    simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
    funext p
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact (hij (g.injective (h1.trans h2.symm))).elim
    · apply h (p*g) p
      intro x hx
      simp at hx
      rcases hx with rfl|rfl <;> simp [h1,h2]
    · refine Eq.trans (h (p*g) (p * Equiv.swap i j) ?_) (congrFun he p)
      intro x hx
      simp at hx
      rcases hx with rfl|rfl <;> simp [h1,h2]
    · exact (hij (g.injective (h1.trans h2.symm))).elim
  · rintro ⟨S,hs,hf,hh⟩
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hs
    refine ⟨i,j,hij,fixed_uses hf,hh,hf _ ?_⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> simp

end LSM.Ring
