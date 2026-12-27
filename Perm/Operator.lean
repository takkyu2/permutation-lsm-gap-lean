module

public import Perm.Pull

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable {I : Type} [Fintype I] [DecidableEq I] {H : Hopping V A} {R : Relabel I V}

omit [Fintype I] [DecidableEq I] in
theorem operator (h : ∀ s, moves H 0 0 (R s)) :
    ∃ (K : Module.End ℂ (Hilb V)) (ω : Hilb V), Ground (labels R) K ω ∧
      ∀ z : V → ℂ, en K (pack z) = energy H 0 0 z - E₀ H * sqMass z := by
  obtain ⟨p,hp,hm,he,hs⟩ := perron H
  let G := network H p hp hm
  let divide : Hilb V →ₗ[ℂ] (V → ℂ) :=
    { toFun := fun x v => x v / (p v:ℂ)
      map_add' := fun x y => funext fun v => add_div (x v) (y v) _
      map_smul' := fun c x => funext fun v => mul_div_assoc c (x v) (p v:ℂ) }
  let D := (grad G).comp divide
  let K := (LinearMap.adjoint D).comp D
  have hK (z : V → ℂ) : ⟪K (pack z),pack z⟫_ℂ =
      (↑(energy H 0 0 z - E₀ H * sqMass z) : ℂ) := by
    have hh : lift p (divide (pack z)) = z := by
      funext v
      exact mul_div_cancel₀ (z v) (show (p v:ℂ) ≠ 0 by exact_mod_cast (hp v).ne')
    have ht := transform H hp hm hs 0 0 (divide (pack z))
    rw [hh,form_zero] at ht
    rw [LinearMap.comp_apply,LinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K]
    change (‖grad G (divide (pack z))‖:ℂ)^2 = _
    rw [← Complex.ofReal_pow,grad_sq,ht]
  have hk (x y) : ⟪K x,y⟫_ℂ = ⟪x,K y⟫_ℂ := by
    simp only [K,LinearMap.comp_apply,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_right]
  have hv (z : V → ℂ) : en K (pack z) = energy H 0 0 z - E₀ H * sqMass z := by
    rw [en,← hk,hK,Complex.ofReal_re]
  refine ⟨K,pack (amp p),⟨?_,?_,?_,hk,?_,?_⟩,hv⟩
  · have hw := pack_norm (amp p)
    rw [amp_mass,hm] at hw
    nlinarith only [norm_nonneg (pack (amp p)),hw]
  · have hw := hK (amp p)
    rw [amp_mass,hm,mul_one,he,sub_self,Complex.ofReal_zero,LinearMap.comp_apply,
      LinearMap.adjoint_inner_left,inner_self_eq_zero] at hw
    change LinearMap.adjoint D (D _) = _
    rw [hw,map_zero]
  · intro x
    change 0 ≤ en K (pack x.ofLp)
    rw [hv]
    exact sub_nonneg.mpr ((least H 0 0).1 _)
  · intro g
    exact congrArg pack (funext fun i => congrArg Complex.ofReal
      (invariant hp hm hs (h g⁻¹) i))
  · intro s
    refine commutes K _ fun z => ?_
    change ⟪K (pack (z ∘ R s⁻¹)),pack (z ∘ R s⁻¹)⟫_ℂ =
      ⟪K (pack z.ofLp),pack z.ofLp⟫_ℂ
    have hw : sqMass (z ∘ R s⁻¹) = sqMass z.ofLp :=
      Equiv.sum_comp (R s⁻¹) (fun j => ‖z j‖^2)
    rw [hK,hK,symmetry (h s⁻¹),hw]

end LSM.Raw
