module

public import Perm.Single

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {N : ℕ} [NeZero N]

def adjacent (r : ZMod N) : ℂ :=
  (if r = 1 then (N:ℂ) - 1 else 0) + (if r = -1 then (N:ℂ) - 1 else 0) - 2
def distance (i j : ZMod N) (p : Config N) := adjacent (p i - p j)

omit [NeZero N] in
theorem adjacent_even (r : ZMod N) : adjacent (-r) = adjacent r := by
  simp only [adjacent,neg_eq_iff_eq_neg,neg_neg,add_comm]

theorem adjacent_row (hn : 1 < N) (p : Config N) (j : ZMod N) :
    ∑ l ∈ ({j} : Finset (ZMod N))ᶜ, adjacent (p l - p j) = 0 := by
  let _ : Fact (1 < N) := ⟨hn⟩
  have hs : ∑ l, adjacent (p l - p j) = ∑ r : ZMod N, adjacent r := by
    exact Fintype.sum_equiv (p.trans (Equiv.addRight (-(p j)))) _ _ fun i => by simp [sub_eq_add_neg]
  have he : ∑ r : ZMod N, adjacent r = -2 := by
    unfold adjacent
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Fintype.sum_ite_eq',Fintype.sum_ite_eq',
      Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    ring
  rw [← Finset.sum_add_sum_compl {j},Finset.sum_singleton,sub_self,he] at hs
  have hh : adjacent (0 : ZMod N) = -2 := by simp [adjacent]
  exact add_left_cancel (a := adjacent (0 : ZMod N)) (by rw [hs,add_zero,hh])

theorem first_row (hn : 1 < N) {i j : ZMod N} (hij : i ≠ j) :
    eraseSum {i,j} i (distance i j) = 0 := by
  funext p
  have he : ({i,j} : Finset (ZMod N)).erase i = {j} := by simp [hij]
  rw [eraseSum,he,Finset.sum_apply]
  apply Eq.trans _ (adjacent_row hn p j)
  apply Finset.sum_congr rfl
  intro l hl
  have hj : j ≠ l := Ne.symm (by simpa using hl)
  simp only [right,distance,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hij.symm hj]

omit [NeZero N] in
theorem distance_symm (i j : ZMod N) : distance i j = distance j i := by
  funext p
  rw [distance,distance,← neg_sub (p j) (p i),adjacent_even]

theorem two_wave (hn : 4 ≤ N) :
    ∃ z : Wave (ZMod N), Pair z ∧ z ≠ 0 ∧ cycle (rotation N) z = 0 := by
  have hl : 1 < N := by omega
  let _ : Fact (1 < N) := ⟨hl⟩
  have he : (0:ZMod N) ≠ 1 := zero_ne_one
  refine ⟨distance 0 1,⟨0,1,he,?_,?_,?_⟩,?_,?_⟩
  · intro p q h
    rw [distance,distance,h 0 (by simp),h 1 (by simp)]
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact first_row hl he
    · rw [distance_symm,Finset.pair_comm]
      exact first_row hl he.symm
  · funext p
    simp only [right,distance,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    rw [← neg_sub (p 0) (p 1),adjacent_even]
  · have ht : (1 : ZMod N) ≠ -1 := by
      intro e
      have h0 : ((2:ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_ofNat,show (2:ZMod N) = 1 + 1 from one_add_one_eq_two.symm]
        exact add_eq_zero_iff_eq_neg.mpr e
      have hh := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hh
      contradiction
    intro hz
    have ht' := congrFun hz 1
    simp only [distance, Equiv.Perm.one_apply,zero_sub,adjacent_even,Pi.zero_apply] at ht'
    simp [adjacent,ht] at ht'
    have hR := congrArg Complex.re ht'
    simp at hR
    have h4 : (4:ℝ) ≤ N := by exact_mod_cast hn
    linarith
  · have heq : left (rotation N) (distance 0 1) = distance 0 1 := by
      funext p
      simp [left,distance,rotation,Equiv.Perm.mul_apply]
    rw [cycle,heq,sub_self,sqMass_zero]

end LSM.Ring
