module

public import Perm.ArcMix

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

theorem exists_tag (hl : 1 < L) (i : Fin L) :
    ∃ z : X L → ℂ, Gtag (rel L) i z ∧ z ≠ 0 := by
  let _ : Fact (1 < L) := ⟨hl⟩
  let z : Fin L → X L → ℂ := fun j x => (x j).val
  have he : ensemble (rel L) z := by
    intro s j
    funext x
    change ((x (s.symm (s j))).val:ℂ) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨active z i,active_st he i,?_⟩
  intro h
  let x : X L := update 0 i 1
  have hx (j : Fin L) : z j x = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j; simp only [z,x,update_self,ZMod.val_one,Nat.cast_one,ite_true]
    simp [z,x,hj]
  have hh := congrFun h x
  simp only [active,mean,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,hx,
    Fintype.sum_ite_eq',ite_true,Fintype.card_fin,mul_one,Pi.zero_apply,sub_eq_zero] at hh
  have hu : (L:ℂ) = 1 := by simpa using (congrArg Inv.inv hh).symm
  have : L = 1 := by exact_mod_cast hu
  omega

variable {η : ℝ}
omit [NeZero L] in
theorem tagged_zero {i : Fin L} {z : X L → ℂ}
    (hz : Gtag (rel L) i z) : meanZero z := by
  intro x
  have hh := congrFun hz.1 x
  simp only [mean,Pi.smul_apply,Finset.sum_apply,comp_apply,smul_eq_mul,Pi.zero_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))

theorem mean_lift (he : 0 < η) (hu : η ≤ 1) {z : X L → ℂ}
    (hz : meanZero (Raw.lift (ψ M η) z)) : meanZero z := by
  intro x
  have hh := hz x
  have ht (s) : ψ M η (rel L s x) = ψ M η x := congrArg Real.sqrt (prob_rel M η s x)
  simp only [Raw.lift,ht,← Finset.mul_sum] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast (ψ_pos M he hu x).ne')

variable [NeZero M] (h : M ≤ L) (he : 0 < η) (hu : η ≤ 1)
include h he hu

theorem wave_mass : ∑ x : X L, ψ M η x ^ 2 = 1 := by
  simp only [ψ_sq _ he hu,prob_mass h]

theorem all_nonsymmetric (i : Fin L) (y : X L → ℂ) (hy : meanZero y) :
    min (dispersion (k (M+M))) (dispersion (k L)) * sqMass y ≤ energy (ψ M η) i 0 y := by
  let p := ψ M η (L := L)
  have hp := ψ_pos (L := L) M he hu
  have hm := wave_mass h he hu
  obtain ⟨u,rfl⟩ := Raw.lift_onto hp y
  have ht := Raw.transform (hamiltonian p) hp hm (ground_equation hp) 0 0 u
  rw [baseline hp,zero_mul,sub_zero,form_zero] at ht
  rw [zero_eq,ht,Raw.mass_lift (hamiltonian p) hp hm]
  have hb := mixture_bound h he hu (mean_lift he hu hy)
  simpa only [mass,Raw.network,plain,hamiltonian,Fintype.sum_prod_type,one_mul,
    ψ_sq _ he hu,jump,p] using hb

theorem gap_bound (hl : 1 < L) (i : Fin L) : dispersion (k (L+L)) ≤ gap (ψ M η) i := by
  obtain ⟨z,hz,h0⟩ := exists_tag hl i
  refine lower ⟨_,hz,positive_mass h0⟩ ?_
  intro y hy hn
  refine (mul_le_mul_of_nonneg_right (le_min (arc_order h) ?_) hn.le).trans
    (all_nonsymmetric h he hu i y (tagged_zero hy))
  have h1 : (2:ℝ) ≤ L := by exact_mod_cast hl
  have hp := Real.pi_pos
  have hx : k L ≤ Real.pi := by
    rw [k,div_le_iff₀ (ppos L)]
    nlinarith
  have hr : k (L+L) ≤ k L :=
    div_le_div_of_nonneg_left (by positivity) (ppos L) (by exact_mod_cast Nat.le_add_right L L)
  exact Cyclic.sector_bound (Cyclic.k_pos _).le hr (by linarith)

omit h he hu [NeZero M] in
theorem gap_full (hl : 1 < L) (i : Fin L) :
    gap (ψ M η) i = bottom sqMass (energy (ψ M η) i 0) (Raw.full (rel L)) := by
  let p := ψ M η (L := L)
  have hm (s) : Raw.moves (hamiltonian p) 0 0 (rel L s) := by
    have hr (x : X L) : p (rel L s x) = p x := congrArg Real.sqrt (prob_rel M η s x)
    refine ⟨invariant hr (transport s),Equiv.prodCongr s (rel L s),?_⟩
    intro e
    exact ⟨rfl,Or.inl ⟨rfl,transport s e.1 e.2,rfl⟩⟩
  have hb := Raw.full_bottom hm (by simpa using hl) i (exists_tag hl i)
  rw [gap,zero_eq]
  exact sub_left_inj.mp hb

theorem ground (i : Fin L) :
    let p := ψ M η (L := L)
    (∀ x, 0 < p x) ∧ sqMass (Raw.amp p) = 1 ∧ E p i 0 = 0 ∧ energy p i 0 (Raw.amp p) = 0 ∧
    (∀ z, energy p i 0 z = 0 → ∃ c : ℂ, z = c • Raw.amp p) ∧
    ContDiffAt ℝ 2 (E p i) 0 := by
  let p := ψ M η (L := L)
  have hp := ψ_pos (L := L) M he hu
  have hm := wave_mass h he hu
  have hs := ground_equation hp
  have hb := baseline hp
  have hE : E p i = Raw.E (hamiltonian p) (disp i) := funext fun a => by
    rw [E,energy_eq,Raw.E]
  refine ⟨hp,(Raw.amp_mass _).trans hm,?_,?_,?_,?_⟩
  · rw [E,zero_eq];exact hb
  · have heq := Raw.transform (hamiltonian p) hp hm hs 0 0 1
    rw [hb,zero_mul,sub_zero,show Raw.lift (ψ M η (L := L)) 1 = Raw.amp (ψ M η) by
      funext v; simp [Raw.lift,Raw.amp]] at heq
    rw [zero_eq,heq];simp [plain]
  · intro z hz
    rw [zero_eq] at hz
    exact Raw.simple _ hp hm hs _ (by rw [hb,zero_mul];exact hz)
  · rw [hE]
    exact Raw.physical_smooth _ hp hm hs _

end LSM.Pure
