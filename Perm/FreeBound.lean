module

public import Perm.Inversion
public import Perm.Fiber

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

def jumps (z : Vec) (d : D) := sqMass (z ∘ shift d - z)

theorem jumps_rev (z : Vec) (d : D) : jumps z (rev d) = jumps z d := by
  rw [jumps,jumps,← norm_isometry _ (shift d)]
  have h : (z ∘ shift (rev d) - z) ∘ shift d = z - z ∘ shift d := by
    funext x
    change z (step (rev d) (step d x)) - z (step d x) = _
    rw [step_rev]; rfl
  rw [h,norm_minus,norm_minus,dot_symm]
  ring

theorem free_form (z : Vec) : H 0 z + 8 * sqMass z = ∑ i, jumps z (i,true) := by
  have h (d : D) : jumps z d = 2 * sqMass z - 2 * dot z (z ∘ shift d) := by
    rw [jumps,norm_minus,norm_isometry,dot_symm]; ring
  have he (i : I) : jumps z (i,false) = jumps z (i,true) := jumps_rev z (i,true)
  have ht : ∑ d, jumps z d = 2 * ∑ i, jumps z (i,true) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    simp only [Fintype.sum_bool,he,two_mul]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,show Fintype.card D = 8 from rfl] at ht
  rw [H,zero_mul,zero_sub,adj_sum,dot_sum]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum]
  norm_num at ht ⊢
  linarith

theorem slice (z : Vec) (i : I) :
    dispersion (k 5) * sqMass (z - Fiber.avg i z) ≤ jumps z (i,true) := by
  have h (x : X) : dispersion (k 5) *
      (∑ a, ‖(z-Fiber.avg i z) (update x i a)‖^2) ≤
      ∑ a, ‖(z ∘ shift (i,true) - z) (update x i a)‖^2 := by
    have hh := Cyclic.poincare _ (Fiber.centered i z x)
    refine hh.trans (le_of_eq ?_)
    simp only [Cyclic.cost,cis_zero,one_mul,Pi.sub_apply,Fiber.avg_update,
      sub_sub_sub_cancel_right,comp_apply,shift,Equiv.coe_fn_mk,step,update_self,
      update_idem,ite_true]
  have he := Finset.sum_le_sum (s := Finset.univ) fun x _ => h x
  rw [← Finset.mul_sum,Fiber.sum_update i (fun x => ‖(z-Fiber.avg i z) x‖^2),
    Fiber.sum_update i (fun x => ‖(z ∘ shift (i,true) - z) x‖^2),nsmul_eq_mul,
    nsmul_eq_mul] at he
  unfold jumps sqMass
  rw [mul_left_comm] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem ns_mean {z : Vec} (hz : ns z) : ∑ x, z x = 0 := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hz x
  have he (s : G) : ∑ x, z (x ∘ s) = ∑ x, z x := by
    simpa only [frame_zero] using Equiv.sum_comp (frame 0 s) z
  rw [Finset.sum_comm] at h
  simp only [he,Finset.sum_const_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

theorem free_lower {z : Vec} (hz : ns z) :
    (-8 + dispersion (k 5)) * sqMass z ≤ H 0 z := by
  have ht := mul_le_mul_of_nonneg_left (Fiber.variance z (ns_mean hz)) (disp_nonneg (k 5))
  rw [Finset.mul_sum] at ht
  have hh := ht.trans (Finset.sum_le_sum fun i _ => slice z i)
  linarith only [hh,free_form z]

end LSM.BH
