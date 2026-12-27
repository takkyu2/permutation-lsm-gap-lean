module

public import Perm.BlockCost

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Block

open Function LSM.Fiber Relation
variable {N M : ℕ} [NeZero M]

open ZMod AddChar

theorem uniform (i : Fin N) (g : ZMod (M+1) → ℝ) :
    (∑ x : X N M, g (site i x)) / volume N M = (∑ h, g h) / ((M+1:ℕ):ℝ) := by
  have he (p : Conf N M) : ∑ h : ZMod (M+1), g (site i (h,p)) = ∑ h, g h :=
    Equiv.sum_comp (Equiv.addRight ((p i).val : ZMod (M+1))) g
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,volume,X,Fintype.card_prod,
    Nat.cast_mul,ZMod.card]
  field_simp

theorem independent (u v : ZMod M → ℂ) {i j : Fin N} (h : i ≠ j) :
    (M:ℂ)^2 * ∑ p : Conf N M, u (p i) * v (p j) =
      Fintype.card (Conf N M) * (∑ a, u a) * ∑ a, v a := by
  have he := sum_update i (fun p : Conf N M => u (p i) * v (p j))
  simp only [update_self,update_of_ne h.symm,← Finset.sum_mul,← Finset.mul_sum,
    ZMod.card,nsmul_eq_mul] at he
  have ht := channel j v
  rw [ZMod.card,nsmul_eq_mul,nsmul_eq_mul] at ht
  rw [sq,mul_assoc,← he,mul_left_comm,ht]
  ring

theorem second (u : ZMod M → ℂ) (hu : ∀ a, ‖u a‖ = 1) (hs : ‖∑ a, u a‖ = 1) :
    ∑ p : Conf N M, ‖∑ i, u (p i)‖^2 =
      Fintype.card (Conf N M) * (N:ℝ) * (1 + ((N:ℝ)-1)/(M:ℝ)^2) := by
  let b : ℂ := Fintype.card (Conf N M) / (M:ℂ)^2
  have hx (i j : Fin N) : (∑ p : Conf N M, u (p i) * conj (u (p j))) =
      b + (if i = j then Fintype.card (Conf N M) - b else 0) := by
    by_cases h : i = j
    · subst j
      simp only [Complex.mul_conj,← Complex.sq_norm,hu,one_pow,Complex.ofReal_one,ite_true,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring
    have he := independent u (fun a => conj (u a)) h
    rw [← map_sum,mul_assoc,Complex.mul_conj,← Complex.sq_norm,hs,one_pow,Complex.ofReal_one,
      mul_one] at he
    rw [ite_eq_right h,add_zero]
    exact (eq_div_iff (pow_ne_zero 2 (show (M:ℂ) ≠ 0 by exact_mod_cast NeZero.ne M))).mpr
      ((mul_comm _ _).trans he)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Conf N M)),hx]
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq',Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,b]
  push_cast
  ring

theorem structure_exact (M N : ℕ) [NeZero M] [NeZero N] :
    structureFactor N M = 1 + ((N:ℝ)-1)/(M:ℝ)^2 := by
  have he (h : ZMod (M+1)) : ‖∑ j : ZMod M, stdAddChar (h + (j.val : ZMod (M+1)))‖ = 1 := by
    have hs := Cyclic.char_sum (N := M+1) (by have := NeZero.ne M; omega)
    rw [Path.sum_residues,Finset.sum_range_succ] at hs
    rw [Path.sum_residues]
    have ht : ∑ j ∈ Finset.range M, stdAddChar (h + ((j:ZMod M).val : ZMod (M+1))) =
        stdAddChar h * ∑ j ∈ Finset.range M, stdAddChar (j:ZMod (M+1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by
        rw [val_natCast_of_lt (Finset.mem_range.mp hj),AddChar.map_add_eq_mul]
    rw [ht,eq_neg_of_add_eq_zero_left hs,norm_mul,norm_neg,Cyclic.char_norm,Cyclic.char_norm,one_mul]
  have hh (h : ZMod (M+1)) : ∑ p : Conf N M, ‖rho (h,p)‖^2 =
      Fintype.card (Conf N M) * (N:ℝ) * (1 + ((N:ℝ)-1)/(M:ℝ)^2) :=
    second (fun j => stdAddChar (h + (j.val : ZMod (M+1)))) (fun _ => Cyclic.char_norm _) (he h)
  rw [structureFactor,Fintype.sum_prod_type]
  simp only [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,volume,X,
    Fintype.card_prod,Nat.cast_mul]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

end LSM.Block
