module

public import Perm.Orbit

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

theorem separation : (9:ℝ)/100 < dispersion (k 20) := by
  have ht : Real.sqrt 5 < 56/25 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have hh := Real.cos_two_mul (Real.pi / 10)
  rw [show 2*(Real.pi/10) = Real.pi / 5 by ring,Real.cos_pi_div_five] at hh
  rw [dispersion,show k 20 = Real.pi / 10 by unfold k; norm_num;ring]
  nlinarith [sq_nonneg (Real.cos (Real.pi / 10) - 191/200)]

theorem row_bound (u : Row) :
    9/100 * sqMass (rem u) ≤ sqMass (u ∘ next - u) := by
  let f := fun b t => rem u (orbit t b)
  have he (t : ZMod 20) (b : Board) : f b (t+1) - f b t =
      (u ∘ next - u) (orbit t b) := by
    dsimp only [f]
    rw [← orbit_sum,orbit_one]
    have hh (c : Board) : part u (next c) = part u c := projected u _ _ _
    simp only [rem,Pi.sub_apply,hh,sub_sub_sub_cancel_right,comp_apply]
  have ht (b : Board) :
      dispersion (k 20) * (∑ t, ‖rem u (orbit t b)‖^2) ≤
      ∑ t, ‖(u ∘ next - u) (orbit t b)‖^2 := by
    have h := Cyclic.poincare (f b) (rem_zero u b)
    simp only [Cyclic.cost,cis_zero,one_mul,he] at h
    exact h
  have hs (z : Row) : (∑ b, ∑ t, ‖z (orbit t b)‖^2) = 20 * sqMass z := by
    rw [Finset.sum_comm]
    have hh (t) : ∑ b, ‖z (orbit t b)‖^2 = sqMass z := norm_isometry z (orbit t)
    simp only [hh,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    norm_num
  have hv := Finset.sum_le_sum (s := Finset.univ) fun b _ => ht b
  rw [← Finset.mul_sum,hs,hs] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right separation.le (sqMass_nn (rem u))]

theorem constrained (u : Row) :
    dot (write u) (adj (write u)) = 2 * sqMass u - sqMass (u ∘ next - u) := by
  have hh : read (adj (write u)) = u ∘ next + u ∘ prev := funext (one_step u)
  have he : dot u (u ∘ prev) = dot u (u ∘ next) := by
    have hm : (u ∘ prev) ∘ next = u := funext fun b => congrArg u (prev_next b)
    rw [← dot_isometry _ _ next,hm,dot_symm]
  rw [dot_write,hh,dot_add,he,norm_minus,norm_isometry,dot_symm (u ∘ next)]
  ring

theorem kinetic_bound (u : Row) :
    dot (write u) (adj (write u)) ≤ 2 * sqMass u - 9/100 * sqMass (rem u) := by
  rw [constrained]
  exact sub_le_sub_left (row_bound u) _

theorem kinetic_flat {u : Row} (hu : flat u) :
    dot (write u) (adj (write u)) = 2 * sqMass u := by
  rw [constrained,show u ∘ next = u from funext (hu 1 (-1)),sub_self,sqMass_zero,sub_zero]

end LSM.BH
