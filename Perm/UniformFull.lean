module

public import Perm.FullDressed

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable {I : Type} [Fintype I] [DecidableEq I]
variable {R : Relabel I V} {c : ℝ} {B W : (V → ℂ) → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem graph_form (hc : 0 < c) (u v : A → V) (w : A → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hB : ∀ z, B z = ∑ e, w e * ‖z (v e) - z (u e)‖^2)
    (hs : ∀ s z, B (z ∘ R s) = B z) :
    ∃ (K : Module.End ℂ (Hilb V)) (ω : Hilb V), Ground (labels R) K ω ∧
      ∀ z : V → ℂ, en K (pack z) = B z / c := by
  let D : Hilb V →ₗ[ℂ] Hilb A :=
    { toFun := fun z => pack fun e => (Real.sqrt (w e / c):ℂ) * (z (v e) - z (u e))
      map_add' := by intro x y; ext i; simp [pack]; ring
      map_smul' := by intro a x; ext i; simp [pack]; ring }
  let K := (LinearMap.adjoint D).comp D
  have hh (x y) : ⟪K x,y⟫_ℂ = ⟪x,K y⟫_ℂ := by
    simp only [K,LinearMap.comp_apply,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]
  have hK (z : V → ℂ) : ⟪K (pack z),pack z⟫_ℂ = (↑(B z / c) : ℂ) := by
    rw [LinearMap.comp_apply,LinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K]
    change (‖D (pack z)‖:ℂ)^2 = _
    rw [← Complex.ofReal_pow,EuclideanSpace.norm_sq_eq,hB,Finset.sum_div]
    apply congrArg Complex.ofReal
    apply Finset.sum_congr rfl
    intro e _
    change ‖(Real.sqrt (w e / c):ℂ) * (z (v e) - z (u e))‖^2 = _
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (div_nonneg (hw e) hc.le)]
    ring
  let y := pack (1 : V → ℂ)
  let b := (‖y‖:ℂ)⁻¹
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr fun h => by
    have ht := congrArg (fun x : Hilb V => x (Classical.arbitrary V)) h
    exact (one_ne_zero : (1:ℂ) ≠ 0) ht
  refine ⟨K,b • y,⟨?_,?_,?_,hh,?_,?_⟩,fun z => by rw [en,← hh,hK,Complex.ofReal_re]⟩
  · rw [norm_smul,show ‖b‖ = ‖y‖⁻¹ by simp [b],inv_mul_cancel₀ hn.ne']
  · have hd : D y = 0 := by ext e; simp [D,pack,y]
    rw [map_smul,LinearMap.comp_apply,hd,map_zero,smul_zero]
  · intro x
    rw [en,← hh,LinearMap.comp_apply,LinearMap.adjoint_inner_left,norm_cast_inner]
    exact sq_nonneg _
  · intro s; rw [map_smul]; rfl
  · intro s
    refine commutes K _ fun z => ?_
    change ⟪K (pack (z ∘ R s⁻¹)),pack (z ∘ R s⁻¹)⟫_ℂ =
      ⟪K (pack z.ofLp),pack z.ofLp⟫_ℂ
    rw [hK,hK,hs]

omit [Fintype I] [DecidableEq I] [Nonempty V] in
theorem uniform_bottom (hc : 0 < c) (hm : ∀ z, W z = c * sqMass z)
    {K : Module.End ℂ (Hilb V)} (he : ∀ z, en K (pack z) = B z / c)
    {P : (V → ℂ) → Prop} {P' : Hilb V → Prop} (h : ∀ z, P' (pack z) ↔ P z) :
    bottom W B P = gap K P' := by
  unfold gap bottom
  congr 1
  ext r
  constructor
  · rintro ⟨z,hz,hp,rfl⟩
    refine ⟨pack z,(h z).mpr hz,?_,?_⟩
    · rw [hm] at hp; change 0 < ‖pack z‖^2; rw [pack_norm]; exact pos_of_mul_pos_right hp hc.le
    · change en K (pack z) / ‖pack z‖^2 = _
      rw [he,pack_norm,hm,div_div]
  · rintro ⟨x,hx,hp,rfl⟩
    let z := x.ofLp
    have hz : 0 < sqMass z := by rw [← pack_norm];exact hp
    refine ⟨z,(h z).mp hx,by rw [hm];exact mul_pos hc hz,?_⟩
    change B z / W z = en K (pack z) / ‖pack z‖^2
    rw [he,pack_norm,hm,div_div]

theorem uniform_full (hc : 0 < c) (hm : ∀ z, W z = c * sqMass z)
    (u v : A → V) (w : A → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hB : ∀ z, B z = ∑ e, w e * ‖z (v e) - z (u e)‖^2)
    (hs : ∀ s z, B (z ∘ R s) = B z)
    (hn : 1 < Fintype.card I) (i : I) (hne : ∃ z, Gtag R i z ∧ z ≠ 0) :
    bottom W B (Gtag R i) = bottom W B (full R) := by
  obtain ⟨K,ω,hg,he⟩ := graph_form hc u v w hw hB hs
  obtain ⟨z,hz,h0⟩ := hne
  have ht := (pack_tag R i z).mpr hz
  rw [uniform_bottom hc hm he (pack_tag R i),
    full_standard hg i hn ⟨pack z,ht,by rw [pack_norm]; exact positive_mass h0⟩]
  exact (uniform_bottom hc hm he (P := full R)
    (P' := fun x => x ∈ standard (labels R)) (fun _ => Iff.rfl)).symm

end LSM.Raw
