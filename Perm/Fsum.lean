module

public import Perm.Project

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis, Complex.ofReal_add, add_mul, Complex.exp_add]; rfl

theorem cis_neg (x : ℝ) : cis (-x) = conj (cis x) := by
  simp [cis, ← Complex.exp_conj]

@[simp] theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := Complex.exp_ofReal_mul_I_re _

theorem cis_pair (x : ℝ) : cis x + cis (-x) = (2 : ℂ) * Real.cos x := by
  rw [cis_neg, Complex.add_conj, cis_re, Complex.ofReal_mul, Complex.ofReal_ofNat]

@[simp] theorem cis_cancel (x : ℝ) : cis x * cis (-x) = 1 := by
  rw [← cis_add, add_neg_cancel, cis_zero]

@[simp] theorem cis_cancel' (x : ℝ) : cis (-x) * cis x = 1 := by
  rw [mul_comm, cis_cancel]

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : Labels I E}
  {H : E →ₗ[ℂ] E} {Ω : E}

variable {U : I → Un E} {D : E →ₗ[ℂ] E} {T B : I → E →ₗ[ℂ] E} {q : ℝ}

def kick (T B : I → E →ₗ[ℂ] E) (q : ℝ) (i : I) (v : E) :=
  (1 - cis q) • T i v + (1 - cis (-q)) • B i v

theorem jump (a : Nearest H U D T B q) (i : I) (v : E) :
    H (U i v) = U i (H v + kick T B q i v) := by
  have he : (∑ j, (T j (U i v) + B j (U i v))) =
      (∑ j, U i (T j v + B j v)) - U i (kick T B q i v) := by
    rw [← Fintype.sum_ite_eq i (fun _ => U i (kick T B q i v)), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      simp only [a.plus, a.minus, ite_true, kick, sub_smul, one_smul, map_add, map_sub, map_smul]
      abel
    · simp [a.plus, a.minus, h]
  rw [a.ham, he, a.diag, a.ham, map_add, map_sub, map_sum, sub_sub_eq_add_sub]
  abel

theorem inverse_step (S : E →ₗ[ℂ] E) (V : Un E) (x : ℝ)
    (h : ∀ v, S (V v) = cis x • V (S v)) (v : E) :
    V (S (V.symm v)) = cis (-x) • (S v) := by
  have he := h (V.symm v)
  rw [V.apply_symm_apply] at he
  conv_rhs => rw [he, smul_smul, cis_cancel', one_smul]

theorem jump_inv (a : Nearest H U D T B q) (i : I) (v : E) :
    H ((U i).symm v) = (U i).symm (H v + kick T B (-q) i v) := by
  apply (U i).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have he := jump a i ((U i).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply, map_add] at he
  have hp := inverse_step (T i) (U i) q (fun x => by simpa only [ite_true] using a.plus i i x) v
  have hm := inverse_step (B i) (U i) (-q) (fun x => by simpa only [ite_true] using a.minus i i x) v
  rw [he]
  simp only [kick, map_add, map_smul, hp, hm, neg_neg, smul_smul, sub_mul, one_mul, cis_cancel,
    cis_cancel']
  simp only [sub_smul, one_smul]
  abel

theorem inverse_comm (a : Nearest H U D T B q) (i j : I) (x : E) :
    U j ((U i).symm x) = (U i).symm (U j x) := by
  apply (U i).injective
  rw [a.commute, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

theorem norm_inverse_mean (a : Nearest H U D T B q) (Ω : E) :
    sf (fun i => (U i).symm Ω) = sf (fun i => U i Ω) := by
  have hh : ∀ i j, ⟪(U i).symm Ω,(U j).symm Ω⟫_ℂ = ⟪U j Ω,U i Ω⟫_ℂ := by
    intro i j
    rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, inverse_comm a,
      LinearIsometryEquiv.inner_map_eq_flip]
  unfold sf
  rw [← norm_cast_inner, ← norm_cast_inner (∑ i, U i Ω)]
  simp only [sum_inner, inner_sum, hh]
  rw [Finset.sum_comm]

omit [Fintype I] [DecidableEq I] in
theorem inverse_cov (h : Ground L H Ω)
    (u : ∀ (g : Sym I) i x, L.R g (U i x) = U (g i) (L.R g x)) :
    cov L (fun i => (U i).symm Ω) := by
  intro g i
  apply (U (g i)).injective
  rw [← u, LinearIsometryEquiv.apply_symm_apply, h.symm, LinearIsometryEquiv.apply_symm_apply]

theorem off_diagonal (h : Ground L H Ω) (a : Nearest H U D T B q)
    {i j : I} (hne : i ≠ j) :
    ⟪U i Ω, H (U j Ω)⟫_ℂ + ⟪(U j).symm Ω, H ((U i).symm Ω)⟫_ℂ = 0 := by
  have hk : kick T B q j ((U i).symm Ω) = (U i).symm (kick T B q j Ω) := by
    apply (U i).injective
    have hp : U i (T j ((U i).symm Ω)) = T j Ω := by
      simpa only [LinearIsometryEquiv.apply_symm_apply, ite_eq_right hne, one_smul] using
        (a.plus j i ((U i).symm Ω)).symm
    have hm : U i (B j ((U i).symm Ω)) = B j Ω := by
      simpa only [LinearIsometryEquiv.apply_symm_apply, ite_eq_right hne, one_smul] using
        (a.minus j i ((U i).symm Ω)).symm
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [kick, map_add, map_smul, hp, hm]
  have hd := h.herm Ω (U j ((U i).symm Ω))
  rw [h.zero, inner_zero_left, jump a, hk, map_add, inverse_comm a, inner_add_right] at hd
  rw [jump a j Ω, h.zero, zero_add, LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, add_comm]
  exact hd.symm

theorem diagonal (h : Ground L H Ω) (a : Nearest H U D T B q) (i : I) :
    en H (U i Ω) + en H ((U i).symm Ω) =
    2 * (1 - Real.cos q) * (⟪Ω,T i Ω + B i Ω⟫_ℂ).re := by
  have he : (1 - cis q) + (1 - cis (-q)) = (↑(2 * (1 - Real.cos q) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_one]
    linear_combination -(cis_pair q)
  simp only [en, jump a, jump_inv a, h.zero, zero_add, LinearIsometryEquiv.inner_map_map]
  rw [← Complex.add_re, ← inner_add_right]
  have hk : kick T B q i Ω + kick T B (-q) i Ω =
      (↑(2 * (1 - Real.cos q) : ℝ) : ℂ) • (T i Ω + B i Ω) := by
    rw [← he, smul_add, add_smul, add_smul, kick, kick, neg_neg]
    abel
  rw [hk, inner_smul_right, Complex.re_ofReal_mul]

theorem diagonal_mean (h : Ground L H Ω) (a : Nearest H U D T B q)
    (u : ∀ (g : Sym I) i x, L.R g (U i x) = U (g i) (L.R g x)) (i : I) :
    en H (U i Ω) + en H ((U i).symm Ω) = 2 * (1 - Real.cos q) * kappa T B Ω := by
  have hi (V : I → E) (hv : cov L V) (j : I) : en H (V j) = en H (V i) := by
    have ht : V j = L.R (Equiv.swap i j) (V i) := by rw [hv, Equiv.swap_apply_left]
    rw [ht, en, h.inv, LinearIsometryEquiv.inner_map_map, en]
  have hp : cov L (fun j => U j Ω) := fun g j => by rw [u, h.symm]
  have hm := inverse_cov h u
  have he := congrArg (fun x : I → ℝ => ∑ j, x j) (funext (diagonal h a))
  simp_rw [hi _ hp, hi _ hm] at he
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at he
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    let _ : Nonempty I := ⟨i⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [kappa, ← mul_div_assoc, ← he, mul_div_cancel_left₀ _ hn]

theorem projected_row {V : I → E} (h : Ground L H Ω) (hv : cov L V) (i : I) :
    en H (Q L i (V i)) =
    en H (V i) - (∑ j, (⟪V i,H (V j)⟫_ℂ).re) / Fintype.card I := by
  rw [en_proj h, cov_Q hv, map_sub, inner_sub_right, Complex.sub_re, en]
  simp only [mean, map_smul, map_sum, inner_smul_right, inner_sum]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum, div_eq_inv_mul]

theorem projected_sum (h : Ground L H Ω) (a : Nearest H U D T B q)
    (u : ∀ (g : Sym I) i x, L.R g (U i x) = U (g i) (L.R g x)) (i : I) :
    en H (Q L i (U i Ω)) + en H (Q L i ((U i).symm Ω)) =
    (1 - 1 / (Fintype.card I : ℝ)) * (2 * (1 - Real.cos q) * kappa T B Ω) := by
  have hp : cov L (fun j => U j Ω) := fun g j => by rw [u, h.symm]
  have hm := inverse_cov h u
  rw [projected_row h hp, projected_row h hm, sub_add_sub_comm, ← add_div, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · rw [← diagonal_mean h a u i, en, en]
    ring
  · intro j _ hji
    have he := off_diagonal h a (Ne.symm hji)
    have hr : (⟪(U i).symm Ω, H ((U j).symm Ω)⟫_ℂ).re =
        (⟪(U j).symm Ω, H ((U i).symm Ω)⟫_ℂ).re := by
      rw [← h.herm, ← inner_conj_symm, Complex.conj_re]
    rw [hr, ← Complex.add_re, he, Complex.zero_re]
  · simp

theorem nearest_bound (h : Ground L H Ω) (a : Nearest H U D T B q)
    (u : ∀ (g : Sym I) i x, L.R g (U i x) = U (g i) (L.R g x)) (i : I)
    (hs : sf (fun j => U j Ω) < Fintype.card I) :
    gap H (ns L) ≤ gap H (st L i) ∧
    gap H (st L i) ≤ ((Fintype.card I : ℝ) - 1) /
      (Fintype.card I - sf (fun j => U j Ω)) * (1 - Real.cos q) * kappa T B Ω := by
  have hp : cov L (fun j => U j Ω) := fun g j => by rw [u, h.symm]
  have hm := inverse_cov h u
  have np := cov_norm hp i (by rw [LinearIsometryEquiv.norm_map, h.norm])
  have nm := cov_norm hm i (by rw [LinearIsometryEquiv.norm_map, h.norm])
  rw [norm_inverse_mean a] at nm
  have ht := add_le_add (st_trial h i (U i Ω)) (st_trial h i ((U i).symm Ω))
  rw [np, nm, projected_sum h a u] at ht
  let _ : Nonempty I := ⟨i⟩
  have hn : (0 : ℝ) < Fintype.card I := by positivity
  have hd := sub_pos.mpr hs
  refine ⟨st_dom h i (x := U i Ω) ?_,?_⟩
  · rw [np]
    exact sub_pos.mpr ((div_lt_one hn).mpr hs)
  · field_simp at ht ⊢
    linarith

end LSM
