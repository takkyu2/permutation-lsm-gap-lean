module

public import Perm.Standard
public import Perm.Fsum

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {L : Labels I E}
  {H : E →ₗ[ℂ] E} {Ω : E} {V : I → E} {χ : I → ℂ}

def deviations (V : I → E) := fun i => V i - mean V

theorem cov_dev (hv : cov L V) : cov L (deviations V) := by
  intro g i
  unfold deviations
  rw [map_sub,hv,← cov_boson hv i,boson_fixed]

omit [DecidableEq I] in
theorem zero_dev [Nonempty I] (V : I → E) : ∑ i, deviations V i = 0 := by
  have hn : (Fintype.card I:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [deviations,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,mean,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_inv_smul₀ hn,sub_self]

omit [DecidableEq I] in
theorem Phi_dev (hχ : ∑ i, χ i = 0) (V : I → E) : Phi χ (deviations V) = Phi χ V := by
  simp only [Phi,deviations,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hχ,zero_smul,sub_zero]

theorem Phi_standard (hv : cov L V) (hχ : ∑ i, χ i = 0) : Phi χ V ∈ standard L := by
  rw [← Phi_dev hχ]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  let _ : Nonempty I := ⟨i⟩
  exact st_subset (st_of_cov (cov_dev hv) (zero_dev V) i)

def Qmap (L : Labels I E) (i : I) : E →ₗ[ℂ] E where
  toFun := Q L i
  map_add' x y := by
    simp only [Q,marked,boson,mean,map_add,Finset.sum_add_distrib,smul_add]; abel
  map_smul' a x := by
    simp only [Q,marked,boson,mean,map_smul,← Finset.smul_sum,RingHom.id_apply,smul_sub]
    rw [smul_comm a,smul_comm a]

theorem Phi_component (hv : cov L V) (hχ : ∑ i, χ i = 0) (i : I) :
    ((Fintype.card I:ℂ) - 1) • Q L i (Phi χ V) =
      (Fintype.card I:ℂ) • χ i • Q L i (V i) := by
  let _ : Nonempty I := ⟨i⟩
  let W := deviations V
  have hw := cov_dev hv
  have hz := zero_dev V
  have he (j : I) (hj : j ∈ Finset.univ.erase i) :
      ((Fintype.card I:ℂ)-1) • χ j • Qmap L i (W j) = χ j • -W i := by
    rw [smul_comm]
    exact congrArg (χ j • ·) (Q_other hw hz (Finset.mem_erase.mp hj).1.symm)
  have hi : Qmap L i (W i) = W i := Q_eq (st_of_cov hw hz i)
  rw [← Phi_dev hχ,cov_Q hv]
  change ((Fintype.card I:ℂ) - 1) • Qmap L i (∑ j, χ j • W j) =
    (Fintype.card I:ℂ) • χ i • W i
  simp only [map_sum,map_smul,Finset.smul_sum]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),Finset.sum_congr rfl he,hi,← Finset.sum_smul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hχ
  rw [eq_neg_of_add_eq_zero_left hχ,neg_smul,smul_neg,neg_neg,sub_smul,one_smul]
  abel

theorem complex_scale (T : E →ₗ[ℂ] E) (a : ℂ) (x : E) :
    en T (a • x) = ‖a‖^2 * en T x := by
  rw [en,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    mul_comm (conj _),Complex.mul_conj,← Complex.sq_norm,Complex.re_ofReal_mul,en]

end LSM
