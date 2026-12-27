module

public import Perm.Model

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

section Inf
variable {X : Type} {W B : X → ℝ} {P P' : X → Prop}

theorem trial {x : X} (h : ∀ y, 0 ≤ B y) (hp : P x) (hw : 0 < W x) :
    bottom W B P ≤ B x / W x := by
  unfold bottom
  refine csInf_le ⟨0, ?_⟩ ⟨x,hp,hw,rfl⟩
  rintro _ ⟨y,_,hy,rfl⟩
  exact div_nonneg (h y) hy.le

theorem lower {a : ℝ} (hne : ∃ x, P x ∧ 0 < W x)
    (h : ∀ x, P x → 0 < W x → a * W x ≤ B x) : a ≤ bottom W B P := by
  obtain ⟨x,hx,hw⟩ := hne
  refine le_csInf ⟨_,x,hx,hw,rfl⟩ ?_
  rintro _ ⟨y,hy,hwy,rfl⟩
  exact (le_div_iff₀ hwy).mpr (h y hy hwy)

theorem more_states (h : ∀ y, 0 ≤ B y) (hne : ∃ x, P x ∧ 0 < W x)
    (hi : ∀ x, P x → P' x) : bottom W B P' ≤ bottom W B P :=
  lower hne fun x hx hw => (le_div_iff₀ hw).mp (trial h (hi x hx) hw)
end Inf

section Means
variable {J X : Type} [Fintype J] [AddCommGroup X] [Module ℂ X]

theorem mean_const [Nonempty J] (x : X) : mean (fun _ : J => x) = x := by
  simp only [mean, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero (α := J)) _

theorem mean_sub (x y : J → X) : mean (fun j => x j - y j) = mean x - mean y := by
  simp only [mean, Finset.sum_sub_distrib, smul_sub]

theorem mean_equiv (g : Equiv.Perm J) (x : J → X) : mean (fun j => x (g j)) = mean x := by
  rw [mean, mean, Equiv.sum_comp g x]

theorem mean_mean {K : Type} [Fintype K] (x : J → K → X) :
    mean (fun j => mean (x j)) = mean (fun k => mean fun j => x j k) := by
  simp only [mean, ← Finset.smul_sum]
  rw [Finset.sum_comm, smul_comm]
end Means

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : Labels I E}
  {H : E →ₗ[ℂ] E} {Ω : E}

theorem inner_mean {J : Type} [Fintype J] (v : E) (x : J → E) :
    ⟪v, mean x⟫_ℂ = mean fun j => ⟪v, x j⟫_ℂ := by
  simp only [mean, inner_smul_right, inner_sum, smul_eq_mul]

theorem act_mean {J : Type} [Fintype J] (R : Un E) (x : J → E) :
    R (mean x) = mean fun j => R (x j) := by simp only [mean, map_smul, map_sum]

theorem boson_fixed (L : Labels I E) (x : E) (g : Sym I) : L.R g (boson L x) = boson L x := by
  unfold boson
  rw [act_mean]
  simp only [← L.mul]
  exact mean_equiv (Equiv.mulLeft g) (fun a => L.R a x)

theorem boson_act (L : Labels I E) (x : E) (g : Sym I) : boson L (L.R g x) = boson L x := by
  unfold boson
  simp only [← L.mul]
  exact mean_equiv (Equiv.mulRight g) (fun a => L.R a x)

theorem boson_sub (L : Labels I E) (x y : E) :
    boson L (x - y) = boson L x - boson L y := by
  unfold boson
  simp only [map_sub, mean_sub]

theorem boson_eq {x : E} (h : ∀ g, L.R g x = x) : boson L x = x := by
  simp only [boson, h, mean_const]

theorem boson_boson (L : Labels I E) (x : E) : boson L (boson L x) = boson L x :=
  boson_eq (boson_fixed L x)

theorem inner_fixed {x : E} (h : ∀ g, L.R g x = x) (y : E) :
    ⟪x, boson L y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [boson, inner_mean]
  have ht : ∀ g, ⟪x,L.R g y⟫_ℂ = ⟪x,y⟫_ℂ := fun g => by
    conv_lhs => lhs; rw [← h g]
    rw [LinearIsometryEquiv.inner_map_map]
  simp only [ht, mean_const]

theorem boson_self (L : Labels I E) (x y : E) :
    ⟪x,boson L y⟫_ℂ = ⟪boson L x,y⟫_ℂ := by
  rw [← inner_fixed (boson_fixed L x) y, ← inner_conj_symm, ← inner_conj_symm (boson L x)]
  rw [inner_fixed (boson_fixed L y)]

theorem marked_eq {i : I} {x : E} (h : ∀ g : Sym I, g i = i → L.R g x = x) :
    marked L i x = x := by
  let _ : Nonempty {g : Sym I // g i = i} := ⟨1,rfl⟩
  have ht : ∀ g : {g : Sym I // g i = i}, L.R g x = x := fun g => h g g.2
  simp only [marked, ht, mean_const]

theorem marked_fixed (L : Labels I E) (i : I) (x : E) (g : Sym I) (hg : g i = i) :
    L.R g (marked L i x) = marked L i x := by
  let e : Equiv.Perm {g : Sym I // g i = i} := {
    toFun := fun a => ⟨g*a.1, by simp [Equiv.Perm.mul_apply, a.2, hg]⟩
    invFun := fun a => ⟨g⁻¹*a.1, by rw [Equiv.Perm.mul_apply, a.2]; exact g.symm_apply_eq.mpr hg.symm⟩
    left_inv := fun a => Subtype.ext (inv_mul_cancel_left _ _)
    right_inv := fun a => Subtype.ext (mul_inv_cancel_left _ _) }
  unfold marked
  rw [act_mean]
  simp only [← L.mul]
  exact mean_equiv e (fun a => L.R a x)

theorem boson_marked (L : Labels I E) (i : I) (x : E) :
    boson L (marked L i x) = boson L x := by
  let _ : Nonempty {g : Sym I // g i = i} := ⟨1,rfl⟩
  unfold marked
  unfold boson
  simp only [act_mean]
  rw [mean_mean]
  change mean (fun g : {g : Sym I // g i = i} => boson L (L.R g x)) = boson L x
  simp only [boson_act, mean_const]

theorem Q_st (L : Labels I E) (i : I) (x : E) : st L i (Q L i x) := by
  constructor
  · rw [ns, Q, boson_sub, boson_marked, boson_boson, sub_self]
  · intro g hg
    rw [Q, map_sub, marked_fixed L i x g hg, boson_fixed]

theorem Q_eq {i : I} {x : E} (h : st L i x) : Q L i x = x := by
  rw [Q, marked_eq h.2, show boson L x = 0 from h.1, sub_zero]

theorem Q_self (L : Labels I E) (i : I) (x y : E) :
    ⟪x,Q L i y⟫_ℂ = ⟪Q L i x,y⟫_ℂ := by
  rw [Q, Q, inner_sub_right, inner_sub_left, boson_self]
  congr 1
  let _ : Nonempty {g : Sym I // g i = i} := ⟨1,rfl⟩
  have hh : ∀ v w : E, ⟪marked L i v,marked L i w⟫_ℂ = ⟪marked L i v,w⟫_ℂ := by
    intro v w
    have ht : ∀ g : {g : Sym I // g i = i}, ⟪marked L i v,L.R g w⟫_ℂ = ⟪marked L i v,w⟫_ℂ := by
      intro g
      conv_lhs => lhs; rw [← marked_fixed L i v g g.2]
      rw [LinearIsometryEquiv.inner_map_map]
    conv_lhs => rhs; rw [marked]
    rw [inner_mean]
    simp only [ht, mean_const]
  rw [← hh x y, ← inner_conj_symm, ← inner_conj_symm (marked L i x), hh]

theorem cov_boson {V : I → E} (hv : cov L V) (i : I) : boson L (V i) = mean V := by
  unfold cov at hv
  let _ : Nonempty I := ⟨i⟩
  have h1 : ∀ j, boson L (V j) = boson L (V i) := by
    intro j
    simpa only [hv, Equiv.swap_apply_left] using boson_act L (V i) (Equiv.swap i j)
  have h2 : boson L (mean V) = mean V := by
    apply boson_eq
    intro g
    rw [act_mean]
    simp only [hv]
    exact mean_equiv g V
  conv_rhs => rw [← h2, boson]; simp only [act_mean]; rw [mean_mean]
  change _ = mean (fun j => boson L (V j))
  simp only [h1, mean_const]

theorem cov_Q {V : I → E} (hv : cov L V) (i : I) :
    Q L i (V i) = V i - mean V := by
  rw [Q, marked_eq (fun g hg => (hv g i).trans (congrArg V hg)), cov_boson hv i]

theorem norm_cast_inner (v : E) : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖v‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem sq_residual (L : Labels I E) (x : E) :
    ‖x - boson L x‖^2 = ‖x‖^2 - ‖boson L x‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ), boson_self, ← inner_fixed (boson_fixed L x) x,
    RCLike.re_to_complex, norm_cast_inner]
  ring

theorem cov_norm {V : I → E} (hv : cov L V) (i : I) (hn : ‖V i‖ = 1) :
    ‖Q L i (V i)‖^2 = 1 - sf V / Fintype.card I := by
  rw [cov_Q hv, ← cov_boson hv i, sq_residual, hn, cov_boson hv i]
  simp only [sf, mean, norm_smul, norm_inv, Complex.norm_natCast]
  ring

theorem Q_comm (h : Ground L H Ω) (i : I) (x : E) : H (Q L i x) = Q L i (H x) := by
  simp only [Q, boson, marked, mean, map_sub, map_smul, map_sum, h.inv]

theorem en_proj (h : Ground L H Ω) (i : I) (x : E) :
    en H (Q L i x) = (⟪x,H (Q L i x)⟫_ℂ).re := by
  rw [en, ← Q_self, ← Q_comm h, Q_eq (Q_st L i x)]

theorem en_proj_le (h : Ground L H Ω) (i : I) (x : E) :
    en H (Q L i x) ≤ en H x := by
  have h1 : ⟪Q L i x,H x⟫_ℂ = ⟪x,H (Q L i x)⟫_ℂ := by rw [← Q_self, Q_comm h]
  have h2 : ⟪Q L i x,H (Q L i x)⟫_ℂ = ⟪x,H (Q L i x)⟫_ℂ := by
    rw [← Q_self, ← Q_comm h, Q_eq (Q_st L i x)]
  have ht := h.pos (x - Q L i x)
  simp only [en, map_sub, inner_sub_left, inner_sub_right, h2, h1, Complex.sub_re] at ht ⊢
  linarith

theorem st_trial (h : Ground L H Ω) (i : I) (x : E) :
    gap H (st L i) * ‖Q L i x‖^2 ≤ en H (Q L i x) := by
  by_cases hz : Q L i x = 0
  · simp [hz, en]
  · have hw : 0 < ‖Q L i x‖^2 := pow_pos (norm_pos_iff.mpr hz) 2
    exact (le_div_iff₀ hw).mp (trial (W := fun v => ‖v‖^2) h.pos (Q_st L i x) hw)

theorem st_dom (h : Ground L H Ω) (i : I) {x : E} (hx : 0 < ‖Q L i x‖^2) :
    gap H (ns L) ≤ gap H (st L i) :=
  more_states h.pos ⟨_, Q_st L i x, hx⟩ fun _ hy => hy.1

end LSM
