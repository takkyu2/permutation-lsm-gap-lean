module

public import Perm.Ordering

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]

variable {S : Finset I} {z : Wave I}

omit [Fintype I] [DecidableEq I] in
theorem right_twice (g h : Sym I) (z : Wave I) : right g (right h z) = right (g * h) z := by
  funext p; simp only [right,mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem right_one (z : Wave I) : right 1 z = z := by
  funext p; simp [right]

omit [Fintype I] [DecidableEq I] in
theorem uses_action (g : Sym I) (h : uses S z) :
    uses (S.map g.toEmbedding) (right g z) := by
  intro p q hp
  exact h (p*g) (q*g) (fun i hi => hp _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩))

theorem harmonic_action (g : Sym I) (h : harmonic S z) :
    harmonic (S.map g.toEmbedding) (right g z) := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
  have he : (∑ j ∈ (S.erase i)ᶜ, right g (right (Equiv.swap i j) z)) =
      eraseSum (S.map g.toEmbedding) (g i) (right g z) := by
    apply Finset.sum_nbij' g g.symm
    · intro a ha
      simpa [Finset.mem_map,g.injective.eq_iff] using ha
    · intro a ha
      have hm : a ∈ ((S.map g.toEmbedding).erase (g i))ᶜ := ha
      rw [← g.apply_symm_apply a] at hm
      simpa [Finset.mem_map,g.injective.eq_iff,g.symm_apply_eq] using hm
    · simp
    · simp
    · intro a _
      rw [right_twice,right_twice,commute]
  change eraseSum _ (g i) _ = _
  rw [← he]
  funext p
  simpa only [eraseSum,Finset.sum_apply,Pi.zero_apply,right] using congrFun (h i hi) (p*g)

theorem ST_action (g : Sym I) (h : ST z) : ST (right g z) := by
  obtain ⟨hn,i,hu⟩ := h
  exact ⟨(sum_right g z).trans hn,g i,by simpa using uses_action g hu⟩

theorem pair_action (g : Sym I) (h : Pair z) : Pair (right g z) := by
  obtain ⟨i,j,hij,hu,hh,he⟩ := h
  refine ⟨g i,g j,g.injective.ne hij,by simpa using uses_action g hu,
    by simpa using harmonic_action g hh,?_⟩
  rw [right_twice,commute,← right_twice,he]

omit [Fintype I] [DecidableEq I] in
theorem span_stable {P : Wave I → Prop} (h : ∀ g : Sym I, ∀ z, P z → P (right g z)) :
    stable (sector P) := by
  intro g z hz
  induction hz using Submodule.span_induction with
  | mem v hv => exact Submodule.subset_span (h g v hv)
  | zero => exact (sector P).zero_mem
  | add v w _ _ hv hw => exact (sector P).add_mem hv hw
  | smul a v _ hv => exact (sector P).smul_mem a hv

theorem stable_st : stable (sector (ST (I := I))) :=
  span_stable fun g _ => ST_action g
theorem stable_pair : stable (sector (Pair (I := I))) :=
  span_stable fun g _ => pair_action g

end LSM.Ring
