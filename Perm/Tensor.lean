module

public import Perm.Fiber

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Fiber

open Function
variable {I : Type} [DecidableEq I] [Fintype I] {M : ℕ} [NeZero M]

def spring (z : Vec I (ZMod M)) (i : I) :=
  ∑ a : Fin (M-1), ∑ p, ‖z (step i a.val p) - z p‖^2

omit [Fintype I] [NeZero M] in
theorem step_update (i : I) (a : ℕ) (p : I → ZMod M) (r : ZMod M) :
    step i a (update p i r) = update p i (Equiv.swap (a:ZMod M) (a+1) r) := by
  simp [step]

theorem edge_sum (i : I) (a : ℕ) (z : Vec I (ZMod M)) :
    (M:ℝ) * (∑ p, ‖z (step i a p) - z p‖^2) =
      2 * ∑ p, ‖z (update p i ((a:ZMod M)+1)) - z (update p i a)‖^2 := by
  have he := sum_update i (fun p => ‖z (step i a p) - z p‖^2)
  rw [ZMod.card,nsmul_eq_mul] at he
  rw [← he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [step_update]
  exact Seat.swap_energy _ _ (fun r => z (update p i r))

theorem spring_eq (i : I) (z : Vec I (ZMod M)) :
    (M:ℝ) * spring z i = 2 * ∑ p, Path.line (fun r => z (update p i r)) := by
  rw [spring,Finset.mul_sum]
  simp only [edge_sum,← Finset.mul_sum,Path.line]
  rw [Finset.sum_comm (s := Finset.univ (α := I → ZMod M))]
  congr 1
  exact Finset.sum_fin_eq_sum_range _ |>.trans (Finset.sum_congr rfl fun j hj => by
    rw [dite_eq_left (Finset.mem_range.mp hj)])

theorem slice_bound (i : I) (z : Vec I (ZMod M)) :
    2 * dispersion (k (M+M)) * sqMass (z - avg i z) ≤ spring z i := by
  have hb (p : I → ZMod M) : dispersion (k (M+M)) *
      (∑ a, ‖(z-avg i z) (update p i a)‖^2) ≤ Path.line (fun r => z (update p i r)) := by
    refine (Path.path_bound _ (centered i z p)).trans (le_of_eq ?_)
    simp only [Path.line,Pi.sub_apply,avg_update,sub_sub_sub_cancel_right]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun p _ => hb p
  rw [← Finset.mul_sum,sum_update i (fun p => ‖(z - avg i z) p‖^2),ZMod.card,
    nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M))
  rw [spring_eq,sqMass]
  linarith only [ht]

theorem tensor (z : Vec I (ZMod M)) (hz : ∑ p, z p = 0) :
    2 * dispersion (k (M+M)) * sqMass z ≤ ∑ i, spring z i := by
  refine (mul_le_mul_of_nonneg_left (variance z hz)
    (mul_nonneg (by norm_num) (disp_nonneg _))).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => slice_bound i z

end LSM.Fiber
