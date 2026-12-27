module

public import Perm.Gram

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : Labels I E}
  {H : E →ₗ[ℂ] E} {Ω : E} {V : I → E} {χ : I → ℂ}

variable {U : I → Un E} {D : E →ₗ[ℂ] E} {T B : I → E →ₗ[ℂ] E} {q : ℝ}

structure Positive (L : Labels I E) (H : E →ₗ[ℂ] E) : Prop where
  pos : ∀ x, 0 ≤ en H x
  herm : ∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ
  inv : ∀ g x, H (L.R g x) = L.R g (H x)

def intertwines (L : Labels I E) (U : I → Un E) :=
  ∀ (g : Sym I) i x, L.R g (U i x) = U (g i) (L.R g x)

omit [Fintype I] [DecidableEq I] in
theorem inverse_fixed (hs : ∀ g, L.R g Ω = Ω) (u : intertwines L U) :
    cov L (fun i => (U i).symm Ω) := by
  intro g i
  apply (U (g i)).injective
  rw [← u,LinearIsometryEquiv.apply_symm_apply,hs,LinearIsometryEquiv.apply_symm_apply]

theorem cross_residual (h : Positive L H) (a : Nearest H U D T B q)
    {i j : I} (hne : i ≠ j) :
    ⟪U i Ω, H (U j Ω)⟫_ℂ + ⟪(U j).symm Ω, H ((U i).symm Ω)⟫_ℂ =
    ⟪U i Ω,U j (H Ω)⟫_ℂ + ⟪H Ω,U j ((U i).symm Ω)⟫_ℂ := by
  have hk : kick T B q j ((U i).symm Ω) = (U i).symm (kick T B q j Ω) := by
    apply (U i).injective
    have hp : U i (T j ((U i).symm Ω)) = T j Ω := by
      simpa only [LinearIsometryEquiv.apply_symm_apply, ite_eq_right hne, one_smul] using
        (a.plus j i ((U i).symm Ω)).symm
    have hm : U i (B j ((U i).symm Ω)) = B j Ω := by
      simpa only [LinearIsometryEquiv.apply_symm_apply, ite_eq_right hne, one_smul] using
        (a.minus j i ((U i).symm Ω)).symm
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [kick,map_add,map_smul,hp,hm]
  have hd := h.herm Ω (U j ((U i).symm Ω))
  rw [jump a,hk,map_add,inverse_comm a i j (kick T B q j Ω),inner_add_right] at hd
  rw [jump a j Ω,map_add,inner_add_right,add_assoc,hd]
  congr 1
  rw [LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm,add_comm]

theorem re_lower (x y : E) : -(‖x‖ * ‖y‖) ≤ (⟪x,y⟫_ℂ).re :=
  (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y))).1

theorem cross_bound (h : Positive L H) (a : Nearest H U D T B q) (hn : ‖Ω‖ = 1)
    {i j : I} (hne : i ≠ j) :
    -2 * ‖H Ω‖ ≤ (⟪U i Ω,H (U j Ω)⟫_ℂ).re +
      (⟪(U i).symm Ω,H ((U j).symm Ω)⟫_ℂ).re := by
  have hr : (⟪(U i).symm Ω,H ((U j).symm Ω)⟫_ℂ).re =
      (⟪(U j).symm Ω,H ((U i).symm Ω)⟫_ℂ).re := by
    rw [← h.herm, ← inner_conj_symm, Complex.conj_re]
  rw [hr,← Complex.add_re,cross_residual h a hne,Complex.add_re]
  refine le_trans ?_ (add_le_add (re_lower _ _) (re_lower _ _))
  simp only [LinearIsometryEquiv.norm_map,hn]
  exact le_of_eq (by ring)

theorem diagonal_residual (a : Nearest H U D T B q) (i : I) :
    en H (U i Ω) + en H ((U i).symm Ω) =
    2 * en H Ω + 2 * (1 - Real.cos q) * (⟪Ω,T i Ω + B i Ω⟫_ℂ).re := by
  have he : (1 - cis q) + (1 - cis (-q)) = (↑(2 * (1 - Real.cos q) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_one]
    linear_combination -(cis_pair q)
  have hk : kick T B q i Ω + kick T B (-q) i Ω =
      (↑(2 * (1 - Real.cos q) : ℝ) : ℂ) • (T i Ω + B i Ω) := by
    rw [← he,smul_add,add_smul,add_smul,kick,kick,neg_neg]
    abel
  simp only [en,jump a,jump_inv a,LinearIsometryEquiv.inner_map_map,inner_add_right,Complex.add_re]
  have hh := congrArg (fun x => (⟪Ω,x⟫_ℂ).re) hk
  simp only [inner_add_right,Complex.add_re,inner_smul_right,Complex.re_ofReal_mul] at hh
  linarith only [hh]

end LSM
