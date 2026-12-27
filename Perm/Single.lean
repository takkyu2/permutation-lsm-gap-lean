module

public import Perm.Levels

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {N : ℕ} [NeZero N]

def magnon (i : ZMod N) (p : Config N) := ZMod.stdAddChar (p i)

set_option maxHeartbeats 500000 in
theorem one_wave (hn : 1 < N) (i : ZMod N) :
    ST (magnon i) ∧ magnon i ≠ 0 ∧
      cycle (rotation N) (magnon i) = dispersion (k N) * sqMass (magnon i) := by
  have hu : uses {i} (magnon i) := fun p q h => congrArg ZMod.stdAddChar (h i (by simp))
  have hh : harmonic {i} (magnon i) := by
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    funext p
    simp only [eraseSum,Finset.erase_singleton,Finset.compl_empty,Finset.sum_apply,right,
      magnon,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Pi.zero_apply]
    exact (Equiv.sum_comp p ZMod.stdAddChar).trans (Cyclic.char_sum hn)
  refine ⟨⟨harmonic_ns hh (i := i) (by simp),i,hu⟩,?_,?_⟩
  · intro he
    have ht := congrArg (fun z : Wave (ZMod N) => ‖z 1‖) he
    simp [magnon] at ht
  · rw [cycle,sqMass,sqMass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    change ‖ZMod.stdAddChar (p i + (1 : ZMod N)) - ZMod.stdAddChar (p i)‖^2 =
      dispersion (k N) * ‖ZMod.stdAddChar (p i)‖^2
    rw [AddChar.map_add_eq_mul,Cyclic.char_one,mul_comm,← sub_one_mul,norm_mul,mul_pow,
      phase_distance,dispersion]

def orbit (z : Wave (ZMod N)) (p : Config N) (r : ZMod N) :=
  z (Equiv.addRight r * p)

theorem orbit_zero {z : Wave (ZMod N)} (h : ST z) (p : Config N) :
    ∑ r, orbit z p r = 0 := by
  obtain ⟨hn,i,hu⟩ := h
  have he := congrFun (single_harmonic hu hn i (Finset.mem_singleton_self _)) p
  simp only [eraseSum,Finset.erase_singleton,Finset.compl_empty,Finset.sum_apply,right,
    Pi.zero_apply] at he
  apply Eq.trans _ he
  symm
  refine Fintype.sum_equiv (p.trans (Equiv.addRight (-(p i)))) _ _ ?_
  intro j
  apply hu
  intro k hk
  obtain rfl := Finset.mem_singleton.mp hk
  simp [Equiv.Perm.mul_apply,add_comm]

theorem orbit_sum (z : Wave (ZMod N)) :
    ∑ p, sqMass (orbit z p) = N * sqMass z := by
  simp only [sqMass,orbit]
  rw [Finset.sum_comm]
  have ht (r : ZMod N) : ∑ p, ‖z (Equiv.addRight r * p)‖^2 = ∑ p, ‖z p‖^2 :=
    Equiv.sum_comp (Equiv.mulLeft (Equiv.addRight r)) (fun p => ‖z p‖^2)
  simp only [ht,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]

theorem orbit_cost (z : Wave (ZMod N)) :
    ∑ p, Cyclic.cost 0 (orbit z p) = N * cycle (rotation N) z := by
  have he (p : Config N) : Cyclic.cost 0 (orbit z p) =
      sqMass (orbit (left (rotation N) z - z) p) := by
    rw [Cyclic.cost,sqMass]
    apply Finset.sum_congr rfl
    intro r _
    have hg : (Equiv.addRight (r+1) : Config N) = rotation N * Equiv.addRight r := by
      ext i
      simp [Equiv.Perm.mul_apply,rotation,add_assoc]
    simp [orbit,hg,left,mul_assoc]
  simp only [he,orbit_sum,cycle]

theorem single_cycle {z : Wave (ZMod N)} (h : ST z) :
    dispersion (k N) * sqMass z ≤ cycle (rotation N) z := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun p _ =>
    Cyclic.poincare (orbit z p) (orbit_zero h p)
  rw [← Finset.mul_sum, orbit_sum,orbit_cost,mul_left_comm] at ht
  exact le_of_mul_le_mul_left ht (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N) : (0:ℝ)<N)

end LSM.Ring
