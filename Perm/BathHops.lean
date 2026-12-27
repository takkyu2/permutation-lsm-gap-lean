module

public import Perm.Bath

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Bath

open Function ZMod AddChar
variable {I F : Type} [Fintype I] [DecidableEq I] {L : ℕ} [NeZero L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [Fintype I] [NeZero L] in
theorem shift_inv (i : I) (a : ZMod L) (x : X I L) : shift i (-a) (shift i a x) = x := by
  simp [shift]

def reindex (i : I) (a : ZMod L) : Sym (X I L) where
  toFun := shift i a
  invFun := shift i (-a)
  left_inv := shift_inv i a
  right_inv x := by simpa using shift_inv i (-a) x

theorem hop_adj (t : ℝ) (a : ZMod L) (i : I) (y z : Ket I L F) :
    ⟪hop t a i y,z⟫_ℂ = ⟪y,hop t (-a) i z⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Fintype.sum_equiv (reindex i a) _ _ fun x => ?_
  simp only [reindex,Equiv.coe_fn_mk,hop_apply,shift_inv,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]

theorem hop_phase (t : ℝ) (a : ZMod L) (i j : I) (z : Ket I L F) :
    hop t a j (phase i z) =
      (if i = j then stdAddChar a else 1) • phase i (hop t a j z) := by
  apply PiLp.ext
  intro x
  rw [hop_apply,phase_apply,PiLp.smul_apply,phase_apply,hop_apply,smul_comm (t:ℂ)]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,smul_smul]
    have he : stdAddChar (shift i a x i) = stdAddChar a * stdAddChar (x i) := by
      rw [shift,update_self,map_add_eq_mul,mul_comm]
    rw [he,mul_smul,mul_smul]
  · rw [ite_eq_right h,one_smul,shift,update_of_ne h]

theorem hop_sym (s : Sym I) (t : ℝ) (a : ZMod L) (i : I) (z : Ket I L F) :
    (labels I L F).R s (hop t a i z) = hop t a (s i) ((labels I L F).R s z) := by
  apply PiLp.ext
  intro x
  rw [label_apply,hop_apply,hop_apply,label_apply,shift,shift,
    update_comp_eq_of_injective x s.injective]
  rfl

theorem phase_sym : intertwines (labels I L F) phase := by
  intro s i z
  rfl

theorem onsite_sym (W : Coupling L F) (s : Sym I) (z : Ket I L F) :
    (labels I L F).R s (onsite W z) = onsite W ((labels I L F).R s z) := by
  apply PiLp.ext
  intro x
  have hd : density (x ∘ s) = density x := by
    funext a
    exact Equiv.sum_comp s (fun i => if x i = a then 1 else 0)
  rw [label_apply,onsite_apply,hd,onsite_apply,label_apply]

theorem ham_sym (W : Coupling L F) (t : ℝ) (s : Sym I) (z : Ket I L F) :
    ham W t ((labels I L F).R s z) = (labels I L F).R s (ham W t z) := by
  rw [ham_apply,ham_apply,map_sub,onsite_sym,map_sum]
  congr 1
  symm
  exact Fintype.sum_equiv s _ _ fun i => by rw [map_add,hop_sym,hop_sym]

theorem ham_self (W : Coupling L F) (t : ℝ)
    (hW : ∀ n y z, ⟪W n y,z⟫_ℂ = ⟪y,W n z⟫_ℂ) (y z : Ket I L F) :
    ⟪ham W t y,z⟫_ℂ = ⟪y,ham W t z⟫_ℂ := by
  have he : ⟪onsite W y,z⟫_ℂ = ⟪y,onsite W z⟫_ℂ := by
    simp only [PiLp.inner_apply,onsite_apply,hW]
  rw [ham_apply,ham_apply,inner_sub_left,inner_sub_right,he,sum_inner,inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_add_left,inner_add_right,hop_adj,hop_adj,neg_neg,add_comm]

theorem realized (W : Coupling L F) (t : ℝ) :
    Nearest (ham W t : Op I L F) phase (onsite W) (hop t 1) (hop t (-1)) (k L) := by
  refine ⟨ham_apply W t,hop_adj t 1,?_,?_,?_,?_⟩
  · intro i z
    apply PiLp.ext
    intro x
    rw [onsite_apply,phase_apply,_root_.map_smul,phase_apply,onsite_apply]
  · intro i j z
    apply PiLp.ext
    intro x
    rw [phase_apply,phase_apply,phase_apply,phase_apply,smul_comm]
  · intro j i z
    rw [hop_phase,Cyclic.char_one]
  · intro j i z
    have he : stdAddChar (-1:ZMod L) = cis (-k L) := by
      rw [show (-1:ZMod L) = ((-1:ℤ):ZMod L) by simp,ZMod.stdAddChar_coe,cis,k]
      push_cast
      congr 1
      ring
    rw [hop_phase,he]

end LSM.Bath
