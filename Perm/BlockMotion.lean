module

public import Perm.BlockGap
public import Perm.Dressed

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Block

open Function LSM.Fiber Relation
variable {N M : ℕ} [NeZero M]

theorem decrement {a : ZMod M} (h : a ≠ 0) :
    ((a-1).val : ℝ) = (a.val:ℝ) - 1 := by
  have hp : 1 ≤ a.val := Nat.pos_of_ne_zero (fun he => h (ZMod.val_injective M (he.trans ZMod.val_zero.symm)))
  have he : a - 1 = ((a.val-1 : ℕ) : ZMod M) := by
    rw [Nat.cast_sub hp,Nat.cast_one,ZMod.natCast_zmod_val]
  rw [he,ZMod.val_natCast_of_lt (by have := a.val_lt; omega),Nat.cast_sub hp,Nat.cast_one]

omit [NeZero M] in
theorem wrap (h : ZMod (M+1)) :
    ∃ m : ℤ, ((h+1).val:ℝ) = h.val + 1 + m * ((M+1:ℕ):ℝ) := by
  have he : h + 1 = ((h.val+1 : ℕ) : ZMod (M+1)) := by simp
  by_cases ht : h.val + 1 < M+1
  · exact ⟨0,by rw [he,ZMod.val_natCast_of_lt ht];push_cast; ring⟩
  have hh : h.val + 1 = M+1 := by have := h.val_lt; omega
  refine ⟨-1,?_⟩
  rw [he,hh,ZMod.natCast_self,ZMod.val_zero,← congrArg (fun n : ℕ => (n:ℝ)) hh]
  push_cast
  ring

theorem obstacle_shift {x : X N M} (h : free x.2) (i : Fin N) :
    r i (move x) = r i x - 1 := by
  rw [move,ite_eq_left h]
  exact decrement (h i)

theorem displacement (i : Fin N) (e : A N M) :
    ∃ m : ℤ, disp i e = pos i (stop e) - pos i (start e) + m * ((M+1:ℕ):ℝ) := by
  rcases e with ⟨_,_,_⟩ | x
  · exact ⟨0,by simp only [disp,pos,stop,start];push_cast;ring⟩
  · by_cases h : free x.2
    · obtain ⟨m,hm⟩ := wrap x.1
      refine ⟨-m,?_⟩
      simp only [disp,pos,stop,start,obstacle_shift h]
      simp only [move,ite_eq_left h]
      rw [hm]
      push_cast
      ring
    · exact ⟨0,by simp [disp,stop,start,move,h]⟩

omit [NeZero M] in
theorem rel_move (s : Sym (Fin N)) (x : X N M) :
    move (rel N M s x) = rel N M s (move x) := by
  have he : free (rel N M s x).2 ↔ free x.2 := by
    change (∀ j, x.2 (s.symm j) ≠ 0) ↔ (∀ j, x.2 j ≠ 0)
    exact (s.symm.surjective.forall (p := fun j => x.2 j ≠ 0)).symm
  unfold move
  split_ifs with h h' h' <;> first | rfl | tauto

omit [NeZero M] in
theorem shift_move (x : X N M) : move (shift N M x) = shift N M (move x) := by
  unfold move
  rw [show (shift N M x).2 = x.2 from rfl]
  split_ifs <;> rfl

def changeEdge (s : Sym (Fin N)) (p : Sym (X N M)) : Sym (A N M) :=
  Equiv.sumCongr (Equiv.prodCongr s (Equiv.prodCongr (Equiv.refl _) p)) p

omit [NeZero M] in
theorem change_stop (s : Sym (Fin N)) (e : A N M) :
    stop (changeEdge s (rel N M s) e) = rel N M s (stop e) := by
  rcases e with ⟨i,a,x⟩|x
  · change (x.1,step (s i) a (x.2 ∘ s.symm)) = (x.1,step i a x.2 ∘ s.symm)
    rw [step,step,comp_apply,Equiv.symm_apply_apply]
    conv_rhs => rw [show update x.2 i (Equiv.swap (a.val:ZMod M) (a.val+1) (x.2 i)) ∘ s.symm =
      update (x.2 ∘ s.symm) (s i) (Equiv.swap (a.val:ZMod M) (a.val+1) (x.2 i)) by
        simpa using update_comp_eq_of_injective x.2 s.symm.injective (s i)
          (Equiv.swap (a.val:ZMod M) (a.val+1) (x.2 i))]
  · exact rel_move s x

omit [NeZero M] in
theorem change_start (s : Sym (Fin N)) (p : Sym (X N M)) (e : A N M) :
    start (changeEdge s p e) = p (start e) := by cases e <;> rfl

omit [NeZero M] in
theorem r_rel (s : Sym (Fin N)) (i : Fin N) (x : X N M) :
    r (s i) (rel N M s x) = r i x := by
  simp only [r,rel_apply,comp_apply,Equiv.symm_apply_apply]

variable {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
include ht hv

theorem twisted (N : ℕ) (hm : 1 < M) :
    ParticleTwist (graph N hm ht hv) (rel N M) (M+1) pos disp := by
  refine ⟨by omega,fun s i x => by rw [pos,r_rel]; rfl,?_,displacement⟩
  intro s i
  refine ⟨fun _ => rfl,changeEdge s (rel N M s),fun e =>
    ⟨by cases e <;> rfl,Or.inl ⟨change_start _ _ _,change_stop _ _,?_⟩⟩⟩
  cases e with
  | inr => rfl
  | inl u =>
    change r (s i) (stop (changeEdge s (rel N M s) (.inl u))) -
      r (s i) (start (changeEdge s (rel N M s) (.inl u))) = _
    rw [change_stop,change_start,r_rel,r_rel]
    rfl

theorem translated (hm : 1 < M) (i : Fin N) :
    carries (graph N hm ht hv) (disp i) (disp i) (shift N M) := by
  refine ⟨fun _ => rfl,changeEdge 1 (shift N M),fun e =>
    ⟨by cases e <;> rfl,Or.inl ⟨change_start _ _ _,?_,?_⟩⟩⟩
  · cases e with
    | inr x => exact shift_move x
    | inl => rfl
  · cases e <;> rfl

end LSM.Block
