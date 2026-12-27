module

public import Perm.Residual

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : Labels I E}
  {H : E →ₗ[ℂ] E} {Ω : E} {V : I → E} {χ : I → ℂ}

variable {U : I → Un E} {D : E →ₗ[ℂ] E} {T B : I → E →ₗ[ℂ] E} {q : ℝ}

theorem constant_diagonal (h : Positive L H) (a : Nearest H U D T B q)
    (u : intertwines L U) (hs : ∀ g, L.R g Ω = Ω) (i : I) :
    en H (U i Ω) + en H ((U i).symm Ω) =
    2 * en H Ω + 2 * (1 - Real.cos q) * kappa T B Ω := by
  have hi (V : I → E) (hv : cov L V) (j : I) : en H (V j) = en H (V i) := by
    have ht : V j = L.R (Equiv.swap i j) (V i) := by rw [hv, Equiv.swap_apply_left]
    rw [ht, en, h.inv, LinearIsometryEquiv.inner_map_map, en]
  have hp : cov L (fun j => U j Ω) := fun g j => by rw [u,hs]
  have hm := inverse_fixed hs u
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ => diagonal_residual (Ω := Ω) a j)
  simp_rw [hi _ hp, hi _ hm] at he
  rw [Finset.sum_add_distrib (f := fun _ : I => 2 * en H Ω),Finset.sum_const,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,← Finset.mul_sum] at he
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    let _ : Nonempty I := ⟨i⟩
    exact_mod_cast Fintype.card_ne_zero
  unfold kappa
  field_simp
  linarith only [he]

theorem row_lower (h : Positive L H) (hv : cov L V) (i : I) :
    gap H (st L i) * ‖Q L i (V i)‖^2 ≤
    en H (V i) - (∑ j, (⟪V i,H (V j)⟫_ℂ).re) / Fintype.card I := by
  have he (x) : H (Q L i x) = Q L i (H x) := by
    simp only [Q,boson,marked,mean,map_sub,map_smul,map_sum,h.inv]
  have ht : gap H (st L i) * ‖Q L i (V i)‖^2 ≤ en H (Q L i (V i)) := by
    by_cases h0 : Q L i (V i) = 0
    · simp [h0,en]
    have hw := pow_pos (norm_pos_iff.mpr h0) 2
    exact (le_div_iff₀ hw).mp (trial (W := fun v => ‖v‖^2) h.pos (Q_st L i _) hw)
  refine ht.trans (le_of_eq ?_)
  rw [en,← Q_self,← he,Q_eq (Q_st L i (V i)),cov_Q hv,map_sub,inner_sub_right,Complex.sub_re,en]
  simp only [mean,map_smul,map_sum,inner_smul_right,inner_sum]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,
    Complex.re_sum,div_eq_inv_mul]

theorem approximate_bound (h : Positive L H) (a : Nearest H U D T B q)
    (u : intertwines L U) (i : I) (hx : ∀ g, L.R g Ω = Ω) (hn : ‖Ω‖ = 1) :
    gap H (st L i) * (Fintype.card I - sf (fun j => U j Ω)) ≤
    ((Fintype.card I:ℝ) - 1) * ((1-Real.cos q)*kappa T B Ω + 2 * ‖H Ω‖) := by
  have hp : cov L (fun j => U j Ω) := fun g j => by rw [u,hx]
  have hm := inverse_fixed hx u
  have np := cov_norm hp i (by rw [LinearIsometryEquiv.norm_map,hn])
  have nm := cov_norm hm i (by rw [LinearIsometryEquiv.norm_map,hn])
  rw [norm_inverse_mean a] at nm
  have ht := add_le_add (row_lower h hp i) (row_lower h hm i)
  rw [np,nm,sub_add_sub_comm,← add_div,← Finset.sum_add_distrib,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at ht
  let C := fun j => (⟪U i Ω,H (U j Ω)⟫_ℂ).re +
      (⟪(U i).symm Ω,H ((U j).symm Ω)⟫_ℂ).re
  have he := constant_diagonal h a u hx i
  have hu : C i = 2 * en H Ω + 2 * (1 - Real.cos q) * kappa T B Ω := he
  have hf : ∑ _j ∈ Finset.univ.erase i, (-2 * ‖H Ω‖) ≤ ∑ j ∈ Finset.univ.erase i, C j :=
    Finset.sum_le_sum fun _ hj => cross_bound h a hn (Finset.mem_erase.mp hj).1.symm
  let _ : Nonempty I := ⟨i⟩
  have hn' := Fintype.card_pos (α := I)
  have hn0 : (0:ℝ) < Fintype.card I := by exact_mod_cast hn'
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,nsmul_eq_mul,
    Nat.cast_sub hn',Nat.cast_one] at hf
  have hε : en H Ω ≤ ‖H Ω‖ := by
    simpa only [en,hn,one_mul] using (Complex.re_le_norm _).trans (norm_inner_le_norm Ω (H Ω))
  have hv := mul_le_mul_of_nonneg_left hε
    (sub_nonneg.mpr (show (1:ℝ) ≤ Fintype.card I by exact_mod_cast hn'))
  rw [he] at ht
  unfold C at hu hf
  rw [hu] at ht
  field_simp at ht
  linarith only [hf,hv,ht]

theorem threshold_bound {α : Type} {l : Filter α} [l.NeBot] (h : Positive L H)
    (a : Nearest H U D T B q) (u : intertwines L U) (i : I) (z : α → E)
    (hz : ∀ n, ‖z n‖ = 1) (sym : ∀ n g, L.R g (z n) = z n)
    (h0 : Tendsto (fun n => ‖H (z n)‖) l (𝓝 0)) {S κ : ℝ}
    (hS : Tendsto (fun n => sf (fun j => U j (z n))) l (𝓝 S))
    (hk : Tendsto (fun n => kappa T B (z n)) l (𝓝 κ))
    (hs : S < Fintype.card I) :
    gap H (ns L) ≤ gap H (st L i) ∧
    gap H (st L i) ≤ ((Fintype.card I:ℝ)-1) / (Fintype.card I - S) * (1-Real.cos q) * κ := by
  constructor
  · obtain ⟨n,hn⟩ := (hS.eventually (gt_mem_nhds hs)).exists
    have hp : cov L (fun j => U j (z n)) := fun g j => by rw [u,sym]
    refine more_states h.pos ⟨_,Q_st L i (U i (z n)),?_⟩ (fun _ hw => hw.1)
    rw [cov_norm hp i (by rw [LinearIsometryEquiv.norm_map,hz])]
    let _ : Nonempty I := ⟨i⟩
    exact sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < Fintype.card I)).mpr hn)
  · have ht := le_of_tendsto_of_tendsto
      ((hS.const_sub (Fintype.card I : ℝ)).const_mul (gap H (st L i)))
      (((hk.const_mul (1-Real.cos q)).add (h0.const_mul 2)).const_mul ((Fintype.card I:ℝ)-1))
      (Eventually.of_forall fun n => approximate_bound h a u i (sym n) (hz n))
    have hp := sub_pos.mpr hs
    field_simp
    linarith

end LSM
