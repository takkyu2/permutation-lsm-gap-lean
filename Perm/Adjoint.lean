module

public import Perm.Doublet

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Doublet

theorem antiunitary (x y : Ket) (a : ℂ) :
    J (a • x + y) = conj a • J x + J y ∧
    bracket (J x) (J y) = conj (bracket x y) := by
  constructor
  · funext i
    simp [J]
  · rw [bracket,bracket,map_sum]
    refine Fintype.sum_equiv involutions.2.2.1.toPerm _ _ fun i => ?_
    change conj (conj (x (rev i))) * conj (y (rev i)) = conj (conj (x (rev i)) * y (rev i))
    rw [map_mul]

theorem probe_adjoint (x y : Ket) (m : M) :
    bracket x (probe m y) = bracket (probe (-m) x) y := by
  have hu : ∑ i, conj (x i) * U m y i = ∑ i, conj (U (-m) x i) * y i := by
    let e : Sym State := (Equiv.subRight m).prodCongr (Equiv.refl _)
    refine Fintype.sum_equiv e _ _ fun i => ?_
    change conj (x i) * y (i.1 - m,i.2) =
      conj (x (i.1 - m - -m,i.2)) * y (i.1-m,i.2)
    rw [sub_neg_eq_add,sub_add_cancel]
  have hw : ∑ i, conj (x i) * W m y i = ∑ i, conj (W (-m) x i) * y i := by
    let e : Sym State :=
      (Equiv.refl _).prodCongr ((Equiv.subRight m).prodCongr (Equiv.refl _))
    refine Fintype.sum_equiv e _ _ fun i => ?_
    change conj (x i) * y (i.1,i.2.1-m,i.2.2) =
      conj (x (i.1,i.2.1-m - -m,i.2.2)) * y (i.1,i.2.1-m,i.2.2)
    rw [sub_neg_eq_add,sub_add_cancel]
  simp only [bracket,probe,Pi.sub_apply,map_sub,mul_sub,sub_mul,Finset.sum_sub_distrib,hu,hw]

theorem equal_weights (x : Ket) (m : M) : mass (probe m x) = mass (probe (-m) x) := by
  have hn (z : Ket) : mass z = (bracket z z).re := by
    rw [mass,bracket,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [conj_sq,Complex.ofReal_re]
  have hp : probe (-m) (probe m x) = probe m (probe (-m) x) := by
    funext i
    simp only [probe,Pi.sub_apply,U,W,sub_neg_eq_add,add_sub_cancel_right,sub_add_cancel]
    ring
  have he := probe_adjoint x (probe m x) (-m)
  rw [neg_neg] at he
  rw [hn,hn,← he,hp,probe_adjoint]

theorem real_equal {s : ℝ} {x : Ket} (h : J x = x) (m : M) :
    energy s (probe m x) = energy s (probe (-m) x) := by
  have he (z : Ket) : energy s z = (bracket z (H s z)).re := (Complex.re_sum _ _).symm
  have hz := (real_model s x m).2.2.2.1
  rw [h] at hz
  rw [he,he,← hz,(real_model s _ m).2.1,(antiunitary _ _ 1).2,Complex.conj_re]

end LSM.Doublet
