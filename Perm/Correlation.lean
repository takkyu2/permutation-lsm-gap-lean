module

public import Perm.Tabloid
public import Perm.Split

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]
variable {S : Finset I} {z u : Wave I}

def corr (z : Wave I) : Wave I →ₗ[ℂ] ℂ where
  toFun u := ∑ p, conj (z p) * u p
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.mul_sum,mul_left_comm]

theorem corr_self (z : Wave I) : corr z z = (sqMass z:ℂ) := by
  simp [corr,sqMass,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]

theorem corr_zero (hz : z ≠ 0) : corr z z ≠ 0 := by
  rw [corr_self];exact_mod_cast (positive_mass hz).ne'

theorem corr_fixed (hu : fixedBy S u) (h : Sym I) (hh : holds S h) (x : Wave I) :
    corr u (right h x) = corr u x := by
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ ?_
  intro p
  change conj (u p) * x (p*h) = conj (right h u p) * x (p*h)
  rw [hu _ hh]

theorem corr_sum (u : Wave I) (hz : harmonic S z) (p : Sym I) (i : I) (hi : i ∈ S) :
    (∑ j ∈ (S.erase i)ᶜ, corr u (right (p * Equiv.swap i j) z)) = 0 := by
  have he := congrArg (corr u) (congrArg (move p) (hz i hi))
  rw [eraseSum,map_sum,map_sum,map_zero,map_zero] at he
  simpa only [← right_twice] using (show (∑ j ∈ (S.erase i)ᶜ,
    corr u (right p (right (Equiv.swap i j) z))) = 0 from he)

theorem correlation {v w : Wave I} (hz : harmonic S z) (hf : fixedBy S z)
    (hu : fixedBy S u) (hv : harmonic S v) (hh : fixedBy S v) (hw : fixedBy S w)
    (g : Sym I) :
    corr w v * corr u (right g z) = corr u z * corr w (right g v) := by
  apply sub_eq_zero.mp
  refine coefficient_zero (S := S) (F := fun p =>
    corr w v * corr u (right p z) - corr u z * corr w (right p v)) ?_ ?_ ?_ g
  · intro p i hi
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
      corr_sum u hz p i hi,corr_sum w hv p i hi,mul_zero,mul_zero,sub_self]
  · intro h e p
    rw [← right_twice,← right_twice,corr_fixed hu h e,corr_fixed hw h e]
  · intro p e
    rw [hf _ e,hh _ e,mul_comm,sub_self]

omit [Fintype I] [DecidableEq I] in
theorem orbit_mem (z : Wave I) (g : Sym I) : right g z ∈ orbitSpan z :=
  Submodule.subset_span ⟨g,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem orbit_self (z : Wave I) : z ∈ orbitSpan z :=
  right_one z ▸ orbit_mem z 1

omit [Fintype I] [DecidableEq I] in
theorem orbit_min {U : Submodule ℂ (Wave I)} (hu : stable U) (hz : z ∈ U) :
    orbitSpan z ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact hu g z hz

omit [Fintype I] [DecidableEq I] in
theorem orbit_stable (z : Wave I) : stable (orbitSpan z) := by
  intro g x hx
  change move g x ∈ orbitSpan z
  refine (show orbitSpan z ≤ (orbitSpan z).comap (move g) from ?_) hx
  apply Submodule.span_le.mpr
  rintro _ ⟨h,rfl⟩
  change right g (right h z) ∈ orbitSpan z
  rw [right_twice];exact orbit_mem z _

end LSM.Ring
