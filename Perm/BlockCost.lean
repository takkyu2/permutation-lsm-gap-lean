module

public import Perm.BlockMotion

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Block

open Function LSM.Fiber Relation
variable {N M : ℕ} [NeZero M]

def f (i : Fin N) (x : X N M) := (∑ j, r j x) / N - r i x

omit [NeZero M] in
theorem shared (i j : Fin N) (a : Fin (M-1)) (x : X N M) :
    disp i (.inl (j,a,x)) + f i (stop (.inl (j,a,x))) - f i x =
      disp j (.inl (j,a,x)) / N := by
  let y := stop (.inl (j,a,x))
  have he : (∑ k, r k y) - (∑ k, r k x) = r j y - r j x := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single j]
    · intro k _ hk
      simp only [y,stop,r,step,update_of_ne hk,sub_self]
    · simp
  have hh : (∑ k, r k y) = (∑ k, r k x) + (r j y - r j x) := by linarith
  change r i y - r i x + f i y - f i x = (r j y - r j x) / N
  rw [f,f,hh,add_div]
  ring

theorem cancel_move (i : Fin N) (x : X N M) : f i (move x) = f i x := by
  by_cases h : free x.2
  · have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt i.isLt)
    simp only [f,obstacle_shift h,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_div,div_self hn]
    ring
  · rw [move,ite_eq_right h]

omit [NeZero M] in
theorem unit_jump (a : Fin (M-1)) :
    ((a.val:ZMod M)+1).val = a.val + 1 ∧ (a.val : ZMod M).val = a.val := by
  have ht := a.isLt
  rw [← Nat.cast_succ]
  exact ⟨ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)⟩

theorem sum_jump (i : Fin N) (a : Fin (M-1)) :
    ∑ x : X N M, disp i (.inl (i,a,x))^2 = 2 * volume N M / M := by
  let z := fun p : Conf N M => (((p i).val:ℝ):ℂ)
  have hj (p : Conf N M) :
      ‖z (update p i ((a.val:ZMod M)+1)) - z (update p i (a.val:ZMod M))‖^2 = 1 := by
    simp only [z,update_self,(unit_jump a).1,(unit_jump a).2]
    simp
  have ht := edge_sum i a.val z
  simp only [hj,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at ht
  have hh (h : ZMod (M+1)) (p : Conf N M) :
      disp i (.inl (i,a,h,p))^2 = ‖z (step i a.val p) - z p‖^2 := by
    simp only [disp,stop,start,r,z,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [Fintype.sum_prod_type,eq_div_iff (show (M:ℝ) ≠ 0 by exact_mod_cast NeZero.ne M)]
  simp only [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [volume,Fintype.card_prod,Nat.cast_mul]
  linear_combination (Fintype.card (ZMod (M+1)) : ℝ) * ht

variable {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
include ht hv

theorem shared_cost (hm : 1 < M) (i : Fin N) :
    cost (graph N hm ht hv) (disp i) (f i) = t * ((M:ℝ)-1) / (N*M) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt i.isLt)
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hw := (volume_pos N M).ne'
  have hp (j : Fin N) (a : Fin (M-1)) (x : X N M) :
      (disp i (.inl (j,a,x)) + f i (stop (.inl (j,a,x))) - f i (start (.inl (j,a,x))))^2 =
      (disp j (.inl (j,a,x)))^2 / (N:ℝ)^2 := by
    rw [start,shared,div_pow]
  have hb (x : X N M) :
      (disp i (.inr x) + f i (stop (.inr x)) - f i (start (.inr x)))^2 = 0 := by
    simp [disp,start,stop,cancel_move]
  rw [cost,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [graph,rate,Fintype.sum_prod_type (α₁ := Fin (M-1)),hp,hb,mul_zero,Finset.sum_const_zero,
    ← Finset.mul_sum,← Finset.sum_div,sum_jump,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (le_of_lt hm),Nat.cast_one,add_zero]
  field_simp

theorem twist_upper (hm : 1 < M) (i : Fin N) :
    curvature (graph N hm ht hv) (disp i) ≤ 2 * t * ((M:ℝ)-1) / (N*M) := by
  have hh := curvature_le (graph N hm ht hv) (disp i) (f i)
  rw [shared_cost ht hv hm i] at hh
  rw [mul_assoc,mul_div_assoc]
  linarith

end LSM.Block
