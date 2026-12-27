module

public import Perm.Obstacle

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Block

open Function LSM.Fiber Relation
variable {N M : ℕ} [NeZero M]

omit [NeZero M] in
theorem rel_apply (s : Sym (Fin N)) (x : X N M) :
    rel N M s x = (x.1,x.2 ∘ s.symm) := rfl

theorem centered_slice (z : X N M → ℂ) (hz : (mean fun s => z ∘ rel N M s) = 0)
    (h : ZMod (M+1)) : ∑ p, z (h,p) = 0 := by
  have he (p : Conf N M) : ∑ s, z (rel N M s (h,p)) = 0 := by
    have hh := congrFun hz (h,p)
    simp only [mean,Pi.smul_apply,Finset.sum_apply,Function.comp_apply,smul_eq_mul,Pi.zero_apply]
      at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
  have ht (s : Sym (Fin N)) : ∑ p, z (rel N M s (h,p)) = ∑ p, z (h,p) :=
    Equiv.sum_comp (s.arrowCongr (Equiv.refl (ZMod M))) (fun p => z (h,p))
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun p _ => he p)
  rw [Finset.sum_comm] at hh
  simp only [ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem sector_ne (hn : 1 < N) (hm : 1 < M) (i : Fin N) :
    ∃ z : X N M → ℂ, Gtag (rel N M) i z ∧ z ≠ 0 := by
  let _ : Fact (1 < M) := ⟨hm⟩
  let z : Fin N → X N M → ℂ := fun j x => r j x
  have he : ensemble (rel N M) z := by
    intro s j
    funext x
    simp only [z,r,comp_apply,rel_apply,Equiv.symm_apply_apply]
  refine ⟨active z i,active_st he i,?_⟩
  intro h
  let x : X N M := (0,update 0 i 1)
  have hx (j : Fin N) : z j x = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j; simp only [z,r,x,update_self,ZMod.val_one,Nat.cast_one,Complex.ofReal_one,ite_true]
    simp [z,r,x,hj]
  have hh := congrFun h x
  simp only [active,mean,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,hx,
    Fintype.sum_ite_eq',ite_true,Fintype.card_fin,mul_one,Pi.zero_apply,sub_eq_zero] at hh
  have hu : (N:ℂ) = 1 := by simpa using (congrArg Inv.inv hh).symm
  have : N = 1 := by exact_mod_cast hu
  omega

variable {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
include ht hv

theorem slice_energy (hm : 1 < M) (z : X N M → ℂ) :
    plain (graph N hm ht hv) z =
      (t/2 / volume N M) * (∑ h, ∑ i, spring (fun p => z (h,p)) i) +
      (v / volume N M) * ∑ x, ‖z (move x) - z x‖^2 := by
  rw [plain,Fintype.sum_sum_type]
  simp only [graph,rate,start,stop,Fintype.sum_prod_type,← Finset.mul_sum,spring]
  congr 2
  rw [Finset.sum_comm (s := Finset.univ (α := ZMod (M+1)))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem bound_all (hm : 1 < M) (z : X N M → ℂ) (hz : (mean fun s => z ∘ rel N M s) = 0) :
    t * dispersion (k (M+M)) * mass (graph N hm ht hv) z ≤ plain (graph N hm ht hv) z := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun h _ =>
    tensor (fun p => z (h,p)) (centered_slice z hz h)
  rw [← Finset.mul_sum] at hh
  rw [slice_energy ht hv,mass,Fintype.sum_prod_type]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (div_nonneg hv.le
    (volume_pos N M).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  simp only [graph,← Finset.mul_sum]
  convert mul_le_mul_of_nonneg_left hh
    (div_nonneg (half_pos ht).le (volume_pos N M).le) using 1
  unfold sqMass
  ring

theorem lower_bound (hn : 1 < N) (hm : 1 < M) (i : Fin N) :
    t * dispersion (k (M+M)) ≤ stGap (graph N hm ht hv) (rel N M) i := by
  obtain ⟨u,hu,h0⟩ := sector_ne hn hm i
  exact lower ⟨u,hu,mass_pos _ h0⟩ fun z hz _ => bound_all ht hv hm z hz.1

end LSM.Block
