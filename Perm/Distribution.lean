module

public import Perm.Arc

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

variable {η : ℝ}

theorem ppos (L : ℕ) [NeZero L] : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)

omit [NeZero L] in
theorem layer_nonneg (M : ℕ) (a : ZMod L) (x : X L) : 0 ≤ layer M a x := by
  unfold layer
  split <;> positivity

theorem prob_pos (M : ℕ) (he : 0 < η) (hu : η ≤ 1) (x : X L) : 0 < prob M η x := by
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hu) (ppos L).le)
      (Finset.sum_nonneg fun _ _ => layer_nonneg _ _ _))
    (div_pos he (pow_pos (ppos L) _))

theorem prob_le (h : M ≤ L) [NeZero M] (he : 0 < η) (hu : η ≤ 1) (x : X L) :
    prob M η x ≤ 1/(M:ℝ)^L := by
  have ht : ∑ a : ZMod L, layer M a x ≤ ∑ _a : ZMod L, 1/(M:ℝ)^L := by
    refine Finset.sum_le_sum fun a _ => ?_
    unfold layer
    split <;> first | exact le_rfl | positivity
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at ht
  have hp := mul_le_mul_of_nonneg_left ht (div_nonneg (sub_nonneg.mpr hu) (ppos L).le)
  have hh : η / (L:ℝ)^L ≤ η / (M:ℝ)^L := div_le_div_of_nonneg_left he.le
    (pow_pos (ppos M) _) (pow_le_pow_left₀ (ppos M).le (by exact_mod_cast h) _)
  refine (add_le_add hp hh).trans (le_of_eq ?_)
  have hm := ppos M
  have hl := ppos L
  field_simp
  ring

theorem ψ_pos (M : ℕ) (he : 0 < η) (hu : η ≤ 1) (x : X L) : 0 < ψ M η x :=
  Real.sqrt_pos.mpr (prob_pos M he hu x)
theorem ψ_sq (M : ℕ) (he : 0 < η) (hu : η ≤ 1) (x : X L) : (ψ M η x)^2 = prob M η x :=
  Real.sq_sqrt (prob_pos M he hu x).le

theorem prob_move (M : ℕ) (η : ℝ) (b : ZMod L) (x : X L) : prob M η (move b x) = prob M η x := by
  have ht (a : ZMod L) : covers M (a+b) (move b x) ↔ covers M a x := by
    simp [covers,move]
  have hh : (∑ a : ZMod L, layer M a (move b x)) = ∑ a, layer M a x := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun a => ?_
    simp [layer,ht]
  rw [prob,prob,hh]

theorem prob_rel (M : ℕ) (η : ℝ) (s : Sym (Fin L)) (x : X L) :
    prob M η (rel L s x) = prob M η x := by
  have ht (a : ZMod L) : covers M a (rel L s x) ↔ covers M a x :=
    (s.symm.surjective.forall (p := fun i => (x i-a).val < M)).symm
  simp only [prob,layer,ht]

theorem uniform (h : M ≤ L) [NeZero M] (η : ℝ) (i : Fin L) (f : ZMod L → ℝ) :
    (∑ x : X L, prob M η x * f (x i)) = (∑ a, f a) / L := by
  have he (b : ZMod L) : (∑ x : X L, prob M η x * f (x i + b)) =
      ∑ x : X L, prob M η x * f (x i) := by
    refine Fintype.sum_equiv (move b) _ _ fun x => ?_
    rw [prob_move]; rfl
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ => he b
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at hh
  have ht (x : X L) : ∑ b, f (x i+b) = ∑ a, f a := Equiv.sum_comp (Equiv.addLeft _) f
  simp only [← Finset.mul_sum,ht,← Finset.sum_mul,prob_mass h,one_mul] at hh
  rw [eq_div_iff (ppos L).ne',mul_comm]
  exact hh.symm

end LSM.Pure
