module

public import Perm.Project

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : Labels I E}
  {H : E →ₗ[ℂ] E} {Ω : E}

theorem tagged_orbit {x : E} {i : I} (hx : st L i x) :
    ∃ V : I → E, cov L V ∧ ∑ j, V j = 0 ∧ V i = x := by
  let V := fun j => L.R (Equiv.swap i j) x
  have hv : cov L V := by
    intro g j
    let a : Sym I := Equiv.swap i (g j)
    let b : Sym I := g * Equiv.swap i j
    have he : (a⁻¹ * b) i = i := by
      rw [Equiv.Perm.mul_apply]
      apply Equiv.Perm.inv_eq_iff_eq.mpr
      simp [a,b,Equiv.Perm.mul_apply]
    change L.R g (L.R (Equiv.swap i j) x) = L.R a x
    rw [← L.mul]
    have hh := congrArg (L.R a) (hx.2 _ he)
    rw [← L.mul, mul_inv_cancel_left] at hh
    exact hh
  have vi : V i = x := by simp [V]; exact L.one x
  have hm : mean V = 0 := by rw [← cov_boson hv i, vi]; exact hx.1
  let _ : Nonempty I := ⟨i⟩
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact ⟨V,hv,(smul_eq_zero.mp hm).resolve_left (inv_ne_zero hn),vi⟩

theorem st_subset {x : E} {i : I} (hx : st L i x) : x ∈ standard L := by
  obtain ⟨V,hv,hz,vi⟩ := tagged_orbit hx
  exact Submodule.subset_span (show x ∈ {x | ∃ V : I → E, cov L V ∧ ∑ j, V j = 0 ∧
    ∃ j, V j = x} from ⟨V,hv,hz,i,vi⟩)

theorem st_of_cov {V : I → E} (hv : cov L V) (hz : ∑ i, V i = 0) (i : I) :
    st L i (V i) := by
  refine ⟨?_, fun g h => (hv g i).trans (congrArg V h)⟩
  rw [ns, cov_boson hv i, mean, hz, smul_zero]

theorem Q_other {V : I → E} (hv : cov L V) (hz : ∑ i, V i = 0)
    {i j : I} (hij : i ≠ j) :
    ((Fintype.card I : ℂ) - 1) • Q L i (V j) = -V i := by
  apply ext_inner_left ℂ
  intro x
  have he : ∀ k ∈ Finset.univ.erase i, ⟪Q L i x,V k⟫_ℂ = ⟪Q L i x,V j⟫_ℂ := by
    intro k hk
    have hfix : Equiv.swap k j i = i :=
      Equiv.swap_apply_of_ne_of_ne (Ne.symm (Finset.mem_erase.mp hk).1) hij
    have hh := (L.R (Equiv.swap k j)).inner_map_map (Q L i x) (V k)
    rw [(Q_st L i x).2 _ hfix, hv, Equiv.swap_apply_left] at hh
    exact hh.symm
  have hh : (∑ k, ⟪Q L i x,V k⟫_ℂ) = 0 := by rw [← inner_sum, hz, inner_zero_right]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_eq_card_nsmul he,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
    ← Q_self L i x (V i), Q_eq (st_of_cov hv hz i)] at hh
  let _ : Nonempty I := ⟨i⟩
  rw [Nat.cast_sub (Fintype.card_pos (α := I)), Nat.cast_one] at hh
  rw [inner_smul_right, Q_self, inner_neg_right]
  exact eq_neg_of_add_eq_zero_left hh

theorem Q_span {x : E} (hx : x ∈ standard L) :
    ((Fintype.card I : ℂ) - 1) • (∑ i, Q L i x) = (Fintype.card I : ℂ) • x := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨V,hv,hz,j,rfl⟩ := h
    rw [Finset.smul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), Q_eq (st_of_cov hv hz j)]
    have he : ∑ i ∈ Finset.univ.erase j, ((Fintype.card I : ℂ) - 1) • Q L i (V j) =
        ∑ i ∈ Finset.univ.erase j, -V i :=
      Finset.sum_congr rfl fun _ hi => Q_other hv hz (Finset.mem_erase.mp hi).1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hz
    rw [he, Finset.sum_neg_distrib, eq_neg_of_add_eq_zero_left hz, neg_neg, sub_smul, one_smul]
    abel
  | zero => simp [Q, marked, boson, mean]
  | add x y _ _ h k =>
    have ha : ∀ i, Q L i (x+y) = Q L i x + Q L i y := by
      intro i
      simp only [Q, marked, boson, mean, map_add, Finset.sum_add_distrib, smul_add]
      abel
    simp only [ha, Finset.sum_add_distrib, smul_add, h, k]
  | smul a x _ h =>
    have ha : ∀ i, Q L i (a • x) = a • Q L i x := by
      intro i
      simp only [Q, marked, boson, mean, map_smul, ← Finset.smul_sum, smul_sub]
      rw [smul_comm a, smul_comm a]
    simp only [ha, ← Finset.smul_sum]
    rw [smul_comm _ a, h, smul_comm a]

theorem tagged_lower (h : Ground L H Ω) (i j : I) (x : E) :
    gap H (st L i) * ‖Q L j x‖^2 ≤ en H (Q L j x) := by
  obtain ⟨V,hv,hz,vj⟩ := tagged_orbit (Q_st L j x)
  have he : V i = L.R (Equiv.swap j i) (Q L j x) := by
    rw [← vj, hv, Equiv.swap_apply_left]
  have ht := st_trial h i (V i)
  rw [Q_eq (st_of_cov hv hz i), he, LinearIsometryEquiv.norm_map, en, h.inv,
    LinearIsometryEquiv.inner_map_map] at ht
  exact ht

theorem span_sum {x : E} (hx : x ∈ standard L) (T : E →ₗ[ℂ] E) :
    ((Fintype.card I : ℝ) - 1) * (∑ i, (⟪x,T (Q L i x)⟫_ℂ).re) =
    Fintype.card I * (⟪x,T x⟫_ℂ).re := by
  have he := congrArg (fun v => (⟪x,T v⟫_ℂ).re) (Q_span hx)
  simp only [map_smul, map_sum, inner_smul_right, inner_sum] at he
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.re_ofReal_mul, Complex.re_sum, Complex.re_ofReal_mul] at he
  exact he

theorem full_standard (h : Ground L H Ω) (i : I) (hc : 1 < Fintype.card I)
    (hne : ∃ x, st L i x ∧ 0 < ‖x‖^2) :
    gap H (st L i) = gap H (fun x => x ∈ standard L) := by
  refine le_antisymm ?_ (more_states h.pos hne fun _ hx => st_subset hx)
  obtain ⟨v,hv,vp⟩ := hne
  apply lower (W := fun x : E => ‖x‖^2) (P := fun x => x ∈ standard L)
    (B := en H) ⟨v,st_subset hv,vp⟩
  intro x hx _
  have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => tagged_lower h i j x
  have hn : (1 : ℝ) < Fintype.card I := by exact_mod_cast hc
  have hs : ∀ j, ‖Q L j x‖^2 = (⟪x, Q L j x⟫_ℂ).re := by
    intro j
    rw [← norm_cast_inner, ← Q_self, Q_eq (Q_st L j x)]
  simp only [hs, en_proj h, ← Finset.mul_sum] at ht
  have hk := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hn.le)
  have hid := span_sum hx (LinearMap.id (R := ℂ) (M := E))
  simp only [LinearMap.id_apply, norm_cast_inner] at hid
  rw [mul_left_comm, hid, span_sum hx H, mul_left_comm] at hk
  exact le_of_mul_le_mul_left hk (by linarith : (0:ℝ) < Fintype.card I)

end LSM
