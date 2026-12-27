module

public import Perm.Circle20

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

def central (a : ℝ) (u : Row) := ∀ b : Board, ∑ j, u (b.1,b.2 * tr j) = a * u b

variable {a : ℝ} {z : Vec} {u : Row}

theorem central_read (h : eig a z) : central a (read z) := fun b => h (code b)

theorem central_write (h : central a u) : eig a (write u) := by
  intro x
  by_cases hc : clear x
  · obtain ⟨b,rfl⟩ := rep hc
    simp only [K,code_right,write_code,h b]
  · have he (s : G) : ¬clear (x ∘ s) := by rw [clear,hits_label]; exact hc
    simp only [K,write_off _ (he _),Finset.sum_const_zero,write_off _ hc,mul_zero]

theorem central_part (h : central a u) : central a (part u) := by
  intro b
  have he (j : Fin 6) (t : ZMod 20) :
      orbit t (b.1,b.2*tr j) = ((orbit t b).1,(orbit t b).2*tr j) := by
    simp only [orbit,turn_apply,mul_assoc]
  simp only [part,he,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h _,← Finset.mul_sum]
  ring

theorem central_left (h : central a u) (b : Board) :
    ∑ j, u (turn 0 (tr j) b) = a * u b := by
  rw [← h b]
  refine Fintype.sum_equiv (onPairs b.2).symm _ _ ?_
  intro j
  have he := (renamed b.2 ((onPairs b.2).symm j)).2
  rw [show ren b.2 ((onPairs b.2).symm j) = j from (onPairs b.2).apply_symm_apply j] at he
  rw [turn_apply,add_zero,he]

theorem central_sum (h : central a u) (ha : a ≠ 6) (c : Site) :
    ∑ s, u (c,s) = 0 := by
  have hs (j : Fin 6) : (∑ s, u (c,s * tr j)) = ∑ s, u (c,s) :=
    Equiv.sum_comp (Equiv.mulRight (tr j)) (fun s => u (c,s))
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => h (c,s)
  rw [Finset.sum_comm] at he
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at he
  norm_num at he
  exact he.resolve_left (by exact_mod_cast Ne.symm ha)

def orderRep (j : Fin 6) : G := if j = 1 then 1 else tr j

def orders (p : I × Fin 6) : G := rot p.1 * orderRep p.2

set_option maxHeartbeats 1000000 in
theorem orders_all : Bijective orders := by
  apply (Fintype.bijective_iff_injective_and_card orders).mpr
  constructor
  · exact fun i j => (show ∀ i j, orders i = orders j → i = j by decide) i j
  · simp only [G,Sym,I,Fintype.card_perm,Fintype.card_prod,Fintype.card_fin]
    decide

theorem rotation_invariance (hu : flat u) (a : Site) (i : I) (s : G) (b : Board) :
    u (turn a (rot i * s) b) = u (turn 0 s b) := by
  have h := hu a i (turn 0 s b)
  rwa [turn_twice,zero_add] at h

theorem sum_six (hu : flat u) (h : central a u) (ha : a ≠ 6) (b : Board) :
    ∑ j, u (turn 0 (orderRep j) b) = 0 := by
  have hi : (∑ t, u (turn 0 t b)) = 0 := by
    simp only [turn_apply,add_zero]
    exact (Equiv.sum_comp (Equiv.mulRight b.2) (fun s => u (b.1,s))).trans (central_sum h ha _)
  have he := Equiv.sum_comp (Equiv.ofBijective orders orders_all) (fun s => u (turn 0 s b))
  rw [hi,Fintype.sum_prod_type] at he
  simp only [Equiv.ofBijective_apply,orders,rotation_invariance hu,Finset.sum_const,
    Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem reflection (hu : flat u) (h : central a u) (ha : a ≠ 6) (b : Board) :
    u (turn 0 (tr 1) b) = (a+1:ℂ) * u b := by
  have he := central_left h b
  have h0 := sum_six hu h ha b
  have ho : ∀ j, orderRep j = if j = 1 then 1 else tr j := fun _ => rfl
  have ht : turn 0 1 b = b := by simp [turn_apply]
  rw [Fin.sum_univ_six] at he h0
  norm_num [ho,ht] at h0
  linear_combination he - h0

theorem vanish (hu : flat u) (h : central a u) (ha : a = 2 ∨ a = -6) : u = 0 := by
  have he := reflection hu h (by rcases ha with rfl|rfl <;> norm_num)
  funext b
  have hh := he (turn 0 (tr 1) b)
  rw [turn_twice,add_zero,tr_tr,show turn 0 1 b = b by simp [turn_apply],he] at hh
  change u b = 0
  rcases ha with rfl|rfl <;> push_cast at hh
  · linear_combination -1/8 * hh
  · linear_combination -1/24 * hh

end LSM.BH
