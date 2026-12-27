module

public import Perm.Site
public import Perm.Inversion

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

open BH

theorem six_energy (z : Small) : exchanges z = (∑ j, sqMass (left (tr j) z - z)) / 2 := by
  rw [all_pairs,siteExchange]
  let t (i j : BH.I) := sqMass (left (Equiv.swap i j) z - z)
  have hd (i : BH.I) : t i i = 0 := by
    have h0 : left (Equiv.swap i i) z = z := by
      funext p
      rw [left,Equiv.swap_self,show Equiv.refl BH.I = (1:G) from rfl,one_mul]
    unfold t; rw [h0,sub_self,sqMass_zero]
  have hs (i j : BH.I) : t i j = t j i := by unfold t;rw [Equiv.swap_comm]
  change (∑ i : BH.I, ∑ j : BH.I, t i j) / 4 = _
  rw [Fin.sum_univ_six]
  simp only [Fin.sum_univ_four,hd]
  change _ = (t 0 1 + t 0 2 + t 0 3 + t 1 2 + t 1 3 + t 2 3) / 2
  rw [hs 1 0,hs 2 0,hs 3 0,hs 2 1,hs 3 1,hs 3 2]
  ring

variable {z : Small} {a : ℝ}

theorem left_sum (h : four a z) : ∑ j, left (tr j) z = a • z := by
  funext p
  rw [Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
  have he : central a (fun b => z b.2) := fun b => h b.2
  exact central_left he (0,p)

theorem four_exchange (h : four a z) : exchanges z = (6-a)*sqMass z := by
  have ht (j) : sqMass (left (tr j) z - z) = 2*sqMass z - 2*dot z (left (tr j) z) := by
    rw [norm_minus,dot_symm,mass_left];ring
  rw [six_energy]
  simp only [ht,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← dot_sum,left_sum h,dot_scale,dot_self]
  push_cast
  ring

theorem sign_flip (h : four (-6) z) (j : Fin 6) : left (tr j) z = -z := by
  have he : (∑ i, sqMass (left (tr i) z + z)) = 0 := by
    have ht (i) : sqMass (left (tr i) z + z) = 2 * sqMass z + 2 * dot z (left (tr i) z) := by
      rw [norm_plus,dot_symm,mass_left]; ring
    simp only [ht,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← dot_sum,left_sum h,dot_scale,dot_self]
    push_cast
    ring
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sqMass_nn _)).mp he j (Finset.mem_univ _)
  apply eq_neg_of_add_eq_zero_left
  by_contra hn
  exact (positive_mass hn).ne' hh

theorem sign_cycle (h : four (-6) z) : cycle (rot 1) z = 4 * sqMass z := by
  have hh : left (rot 1) z = -z := by
    have he (i : Fin 6) (p : G) : z (tr i*p) = -z p := congrFun (sign_flip h i) p
    funext p
    change z (rot 1 * p) = -z p
    rw [show rot 1 = tr 0 * tr 3 * tr 5 by decide,mul_assoc,mul_assoc,he,he,he,neg_neg]
  rw [cycle,hh]
  have hs : -z-z = (-2:ℝ) • z := by rw [neg_smul,two_smul];abel
  rw [hs,norm_scale]
  norm_num

end LSM.Ring
