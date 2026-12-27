module

public import Perm.Tableaux

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]

variable {z : Wave I} {S : Finset I}

theorem use_erase (hu : uses S z) (i : I) :
    uses (S.erase i) (eraseSum S i z) := by
  intro p q hp
  let T := S.erase i
  have hh (a b : Sym I) (he : ∀ k ∈ T, a k = b k) (j : I) (hj : j ∈ Tᶜ) :
      b.symm (a j) ∈ Tᶜ := by
    apply Finset.mem_compl.mpr
    intro hm
    have hk := he _ hm
    rw [b.apply_symm_apply] at hk
    exact Finset.mem_compl.mp hj (a.injective hk ▸ hm)
  simp only [eraseSum,Finset.sum_apply,right]
  refine Finset.sum_bij' (fun j _ => q.symm (p j)) (fun j _ => p.symm (q j))
    (hh p q hp) (hh q p (fun k hk => (hp k hk).symm)) (by simp) (by simp) ?_
  intro j hj
  apply hu
  intro k hk
  by_cases h : k = i
  · subst k
    simp [Equiv.Perm.mul_apply]
  · have ht := Finset.mem_erase.mpr ⟨h,hk⟩
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne h (fun e : k = j => Finset.mem_compl.mp hj (e ▸ ht)),
      Equiv.swap_apply_of_ne_of_ne h (fun e : k = q.symm (p j) => Finset.mem_compl.mp (hh p q hp j hj) (e ▸ ht))]
    exact hp k ht

omit [DecidableEq I] in
theorem uses_univ (z : Wave I) : uses Finset.univ z := by
  intro p q h
  exact congrArg z (Equiv.ext fun i => h i (Finset.mem_univ i))

theorem support_ne_empty (hn : NS z) (hz : z ≠ 0) (hu : uses S z) : S.Nonempty := by
  by_contra! hh
  apply hz
  funext p
  have he (q : Sym I) : z q = z p := hu q p fun i h => by simp [hh] at h
  have ht := hn
  unfold NS at ht
  conv_lhs at ht => enter [2,q]; rw [he q]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem erase_set (S : Finset I) (i : I) :
    (S.erase i)ᶜ = insert i Sᶜ := by
  ext j
  simp

theorem harmonic_not_full (hz : z ≠ 0) (hs : S.Nonempty) (hh : harmonic S z) :
    S.card < Fintype.card I := by
  by_contra! hn
  obtain ⟨i,hi⟩ := hs
  have he := hh i hi
  have hu : S = Finset.univ := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ _) hn)
  have hfix : right (Equiv.swap i i) z = z := by
    funext p; rw [right,Equiv.swap_self,show Equiv.refl I = (1:Sym I) from rfl,mul_one]
  rw [eraseSum,erase_set,hu,Finset.compl_univ,Finset.sum_insert (Finset.notMem_empty _),Finset.sum_empty,add_zero,hfix] at he
  contradiction

theorem minimal_support (c : Sym I) (J ε : ℝ) (W : Submodule ℂ (Wave I))
    (hs : stable W) (hn : ∀ z ∈ W, NS z) (hw : ∃ x ∈ W, x ≠ 0) :
    ∃ z ∈ W, z ≠ 0 ∧ H c J ε z = bottom sqMass (H c J ε) (fun v => v ∈ W) * sqMass z ∧
      ∃ S : Finset I, 1 ≤ S.card ∧ S.card < Fintype.card I ∧ uses S z ∧ harmonic S z := by
  obtain ⟨x,hx,h0,he,hl⟩ := least_attains W (H_continuous c J ε) (H_smul c J ε) hw
  let l := bottom sqMass (H c J ε) (fun v => v ∈ W)
  let F := Finset.univ.filter fun S : Finset I =>
    ∃ z ∈ W, z ≠ 0 ∧ H c J ε z = l * sqMass z ∧ uses S z
  have ht : F.Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,h0,he,uses_univ x⟩⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image F Finset.card ht
  obtain ⟨z,hz,hne,heq,hu⟩ := (Finset.mem_filter.mp hS).2
  have hh : harmonic S z := by
    intro i hi
    by_contra he'
    obtain ⟨hm,hl'⟩ := null_sum W (H_zero c J ε) (H_para c J ε) hl (S.erase i)ᶜ
      (fun j => right (Equiv.swap i j) z)
      (fun j _ => ⟨hs _ _ hz, by rw [H_right,mass_right]; exact heq⟩)
    have hF : S.erase i ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,_,hm,he',hl',use_erase hu i⟩
    exact (Finset.card_erase_lt_of_mem hi).not_ge (hmin _ hF)
  have hsz := support_ne_empty (hn _ hz) hne hu
  exact ⟨z,hz,hne,heq,S,Finset.card_pos.mpr hsz,harmonic_not_full hne hsz hh,hu,hh⟩

end LSM.Ring
