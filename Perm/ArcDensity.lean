module

public import Perm.DensityOnly

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

open ZMod AddChar

variable [NeZero M]

omit [NeZero L] in
theorem moment (u : ZMod M → ℂ) (hu : ∀ a, ‖u a‖ = 1) :
    ∑ z : Part L M, ‖∑ i, u (z i)‖^2 =
      (M:ℝ)^L * L * (1 + ((L:ℝ)-1) * ‖∑ a, u a‖^2/(M:ℝ)^2) := by
  let b : ℂ := (Fintype.card (Part L M) : ℂ) * (↑(‖∑ a, u a‖^2:ℝ):ℂ) / (M:ℂ)^2
  have hx (i j : Fin L) : (∑ z : Part L M, u (z i) * conj (u (z j))) =
      b + (if i = j then Fintype.card (Part L M) - b else 0) := by
    by_cases h : i = j
    · subst j
      simp only [Complex.mul_conj,← Complex.sq_norm,hu,one_pow,Complex.ofReal_one,ite_true,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring
    have he := Block.independent u (fun a => conj (u a)) h
    rw [← map_sum,mul_assoc,Complex.mul_conj,← Complex.sq_norm] at he
    rw [ite_eq_right h,add_zero]
    exact (eq_div_iff (pow_ne_zero 2 (show (M:ℂ) ≠ 0 by exact_mod_cast NeZero.ne M))).mpr
      ((mul_comm _ _).trans he)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Part L M)),hx]
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq',Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,b,Complex.sq_norm,← Complex.mul_conj]
  rw [show Fintype.card (Part L M) = M^L by simp [Part,ZMod.card]]
  push_cast
  simp only [Complex.mul_conj]
  ring

omit [NeZero L] in
theorem slot_inj (h : M ≤ L) (a : ZMod L) : Injective (slot (M := M) a) := by
  intro u v he
  exact ZMod.val_injective _ (by rw [← slot_val h a u,← slot_val h a v,he])

theorem missing (h : M ≤ L) (hl : 1 < L) (a : ZMod L) :
    ‖∑ r : ZMod M, stdAddChar (slot a r)‖ ≤ (L:ℝ)-M := by
  let S := Finset.univ.image (slot (M := M) a)
  have hc : S.card = M := by
    rw [show S = _ from rfl,Finset.card_image_of_injective _ (slot_inj h a),
      Finset.card_univ,ZMod.card]
  have ht := Finset.sum_add_sum_compl S (stdAddChar (N := L))
  rw [Cyclic.char_sum hl] at ht
  rw [← Finset.sum_image (slot_inj h a).injOn]
  change ‖∑ u ∈ S, stdAddChar u‖ ≤ _
  rw [eq_neg_of_add_eq_zero_left ht,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  simp [Finset.card_compl,hc,ZMod.card,Nat.cast_sub h]

theorem layer_density (h : M ≤ L) (hl : 1 < L) (a : ZMod L) :
    (∑ x, layer M a x * ‖rho x‖^2) ≤
      L * (1 + ((L:ℝ)-1) * ((L:ℝ)-M)^2 / (M:ℝ)^2) := by
  let u := fun r : ZMod M => stdAddChar (slot a r)
  rw [layer_sum h a (fun x => ‖rho x‖^2)]
  change (∑ z : Part L M, ‖∑ i, u (z i)‖^2) / (M:ℝ)^L ≤ _
  rw [moment u (fun _ => Cyclic.char_norm _),mul_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero L (ppos M).ne')]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (missing h hl a) _)
      (sub_nonneg.mpr (by exact_mod_cast hl.le))) (sq_nonneg _))) (ppos L).le

theorem density_bound {η : ℝ} (h : M ≤ L) (hl : 1 < L) (he : 0 < η) (hu : η ≤ 1) :
    structureFactor (ψ M η (L := L)) ≤ 1 + ((L:ℝ)-1) * ((L:ℝ)-M)^2 / (M:ℝ)^2 := by
  have hm := ppos M
  have hn := ppos L
  let B := 1 + ((L:ℝ)-1) * ((L:ℝ)-M)^2 / (M:ℝ)^2
  have hb : 1 ≤ B := le_add_of_nonneg_right (div_nonneg (mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hl.le)) (sq_nonneg _)) (sq_nonneg _))
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun a _ => layer_density h hl a
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at h1
  have h2 := layer_density le_rfl hl 0
  simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    zero_div,add_zero,mul_one] at h2
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1
    (div_nonneg (sub_nonneg.mpr hu) hn.le)) (mul_le_mul_of_nonneg_left
      (h2.trans (le_mul_of_one_le_right hn.le hb)) he.le)
  rw [structureFactor,div_le_iff₀ hn]
  simp only [ψ_sq _ he hu]
  rw [expect M η (fun x => ‖rho x‖^2)]
  refine h3.trans (le_of_eq ?_)
  change (1-η)/L * (L * (L * B)) + η * (L * B) = B * L
  field_simp
  ring

end LSM.Pure
