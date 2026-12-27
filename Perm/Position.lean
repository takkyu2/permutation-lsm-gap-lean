module

public import Perm.Statistics

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Seat

variable {N L : ℕ} [NeZero N] [NeZero L]

open ZMod AddChar

omit [NeZero N] [NeZero L] in
theorem position_shift (i : ZMod N) (z : Space N L) : pos i (shift z) = pos i z + 1 := by
  simp [pos,shift,add_right_comm]

theorem uniform_position (i : ZMod N) (f : ZMod L → ℝ) :
    (∑ z : Space N L, f (pos i z)) / Fintype.card (Space N L) = (∑ h, f h) / L := by
  have he (p : P N) : ∑ h : ZMod L, f (pos i (h,p)) = ∑ h, f h :=
    Equiv.sum_comp (Equiv.addRight ((p i).val : ZMod L)) f
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Space,Fintype.card_prod,
    Nat.cast_mul,ZMod.card]
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp

theorem rho_calc (z : Space N L) :
    rho z = stdAddChar z.1 * ∑ j ∈ Finset.range N, stdAddChar (j : ZMod L) := by
  have he : ∑ i : ZMod N, stdAddChar (((z.2 i).val) : ZMod L) =
      ∑ j ∈ Finset.range N, stdAddChar (j : ZMod L) := by
    rw [Equiv.sum_comp z.2 (fun i => stdAddChar ((i.val):ZMod L)),
      Path.sum_residues]
    exact Finset.sum_congr rfl fun j hj => by rw [val_natCast_of_lt (Finset.mem_range.mp hj)]
  simp only [rho,pos,AddChar.map_add_eq_mul,← Finset.mul_sum,he]

theorem hole_position (z : Space N (N+1)) : rho z = -stdAddChar (z.1 - 1) := by
  have hc := Cyclic.char_sum (N := N+1) (by have := NeZero.ne N; omega)
  rw [Path.sum_residues,Finset.sum_range_succ] at hc
  rw [rho_calc,eq_neg_of_add_eq_zero_left hc,mul_neg,← AddChar.map_add_eq_mul]
  have ht : (N : ZMod (N+1)) + 1 = 0 := by simp [← Nat.cast_succ]
  rw [eq_neg_of_add_eq_zero_left ht,sub_eq_add_neg]

theorem fixed_position (hn : 1 < N) (z : Space N N) : rho z = 0 := by
  rw [rho_calc,← Path.sum_residues,Cyclic.char_sum hn,mul_zero]

theorem factors (hn : 1 < N) :
    structureFactor N (N+1) = 1 / N ∧ structureFactor N N = 0 := by
  simp [structureFactor,hole_position,fixed_position hn]
  rw [div_self (by positivity),one_div]

theorem dressed_eq (h : N ≤ L) (i : ZMod N) (z : Space N L) :
    dressed i z = stdAddChar z.1 * cis (k L * center N) := by
  rw [dressed,pos,AddChar.map_add_eq_mul,mul_assoc,Cyclic.char_val ((z.2 i).val : ZMod L),Cyclic.angle,
    val_natCast_of_lt (lt_of_lt_of_le (z.2 i).val_lt h),← cis_add,r]
  congr 2
  ring

theorem dressed_zero (h : N ≤ L) (i : ZMod N) (z : Space N L) :
    dressed i z - mean (fun j => dressed j z) = 0 := by
  simp only [dressed_eq h,mean,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    smul_eq_mul,inv_mul_cancel_left₀ (show (N:ℂ) ≠ 0 by exact_mod_cast NeZero.ne N),sub_self]

theorem H_move (i j : ZMod N) (J v a : ℝ) (x : Vec N L) (s : Sym (Space N L))
    (hr : ∀ z, r i (s z) = r j z) (hs : ∀ n z, slide n (s z) = s (slide n z))
    (ht : ∀ z, shift (s z) = s (shift z)) :
    H j J v a (x ∘ s) = H i J v a x := by
  have he : exchange j a (x ∘ s) = exchange i a x := by
    unfold exchange
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact Fintype.sum_equiv s _ _ fun z => by simp only [Function.comp_apply,hs,hr]
  have ho : rotation a (x ∘ s) = rotation a x :=
    Fintype.sum_equiv s _ _ fun z => by simp only [Function.comp_apply,ht]
  rw [H,H,he,ho]

theorem symmetries (i : ZMod N) (J v a : ℝ) (x : Vec N L) (g : P N) :
    H i J v a (x ∘ shift) = H i J v a x ∧
    H (g i) J v a (x ∘ rel g) = H i J v a x := by
  let s : Sym (Space N L) := Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)
  let t : Sym (Space N L) := Equiv.prodCongr (Equiv.refl _) (Equiv.mulRight g)
  exact ⟨H_move i i J v a x s (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl),
    H_move i (g i) J v a x t (fun _ => rfl)
      (fun n z => Prod.ext rfl (mul_assoc _ _ _).symm) (fun _ => rfl)⟩

end LSM.Seat
