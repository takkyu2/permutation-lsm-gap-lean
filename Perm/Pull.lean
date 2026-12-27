module

public import Perm.Scope

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable {I : Type}

omit [Nonempty V] in
theorem pack_norm (z : V → ℂ) : ‖pack z‖^2 = sqMass z :=
  EuclideanSpace.norm_sq_eq _

variable [Fintype I] [DecidableEq I] {R : Relabel I V}

omit [Nonempty V] in
theorem pack_mean (R : Relabel I V) (z : V → ℂ) :
    boson (labels R) (pack z) = pack (mean (fun s => z ∘ R s)) := by
  let M := (WithLp.linearEquiv 2 ℂ (V → ℂ)).symm
  have hh (s : Sym I) : (labels R).R s (pack z) = M (z ∘ R s⁻¹) := rfl
  rw [boson]
  simp only [hh,mean,← map_sum,← map_smul]
  exact congrArg M (mean_equiv (Equiv.inv _) (fun s => z ∘ R s))

omit [Nonempty V] in
theorem pack_tag (R : Relabel I V) (i : I) (z : V → ℂ) :
    st (labels R) i (pack z) ↔ Gtag R i z := by
  rw [st,ns,pack_mean,Gtag]
  constructor
  · rintro ⟨h,hg⟩
    refine ⟨congrArg WithLp.ofLp h,fun s hs => ?_⟩
    have hh := hg s⁻¹ (Equiv.Perm.inv_eq_iff_eq.mpr hs.symm)
    change pack (z ∘ R (s⁻¹)⁻¹) = pack z at hh
    rw [inv_inv] at hh
    exact congrArg WithLp.ofLp hh
  · rintro ⟨h,hg⟩
    exact ⟨congrArg pack h,fun s hs =>
      congrArg pack (hg s⁻¹ (Equiv.Perm.inv_eq_iff_eq.mpr hs.symm))⟩

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem commutes (T : E →ₗ[ℂ] E) (U : Un E)
    (h : ∀ z, ⟪T (U z),U z⟫_ℂ = ⟪T z,z⟫_ℂ) (z : E) :
    T (U z) = U (T z) := by
  apply ext_inner_right ℂ
  intro y
  obtain ⟨y,rfl⟩ := U.surjective y
  rw [LinearIsometryEquiv.inner_map_map,inner_map_polarization,inner_map_polarization T y]
  simp only [← U.map_smul,← U.map_add,← U.map_sub,h]
end

end LSM.Raw
