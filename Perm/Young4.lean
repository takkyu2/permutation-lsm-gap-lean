module

public import Perm.Schur

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

def chi (j : Fin 5) (b : Board) : ℂ := character j b.2
def induced (j : Fin 5) (b : Board) := ∑ i, chi j (turn 0 (rot i) b)

theorem chi_central (j : Fin 5) : central (content j) (chi j) := by
  intro b
  have he : ∑ i, character j (b.2 * tr i) = content j * character j b.2 := by
    rw [← character_product]
    refine Fintype.sum_equiv (onPairs b.2) _ _ ?_
    intro i
    exact congrArg _ (renamed b.2 i).2.symm
  simp only [chi]
  exact_mod_cast he

theorem chi_ne (j : Fin 5) : chi j ≠ 0 := by
  intro he
  have h := congrFun he (0,1)
  change (character j 1 : ℂ) = 0 at h
  rw [character_one] at h
  exact (show ∀ k, dim k ≠ 0 by decide) j (by exact_mod_cast h)

theorem nonempty (j : Fin 5) : ∃ z, eig (content j) z ∧ 0 < sqMass z := by
  refine ⟨write (chi j),central_write (chi_central j),?_⟩
  rw [write_norm]
  exact positive_mass (chi_ne j)

theorem induced_central (j : Fin 5) : central (content j) (induced j) := by
  intro b
  rw [induced,Finset.mul_sum]
  simp only [induced]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := chi_central j (turn 0 (rot i) b)
  simpa only [turn_apply,mul_assoc] using hh

theorem induced_flat (j : Fin 5) : flat (induced j) := by
  intro a i b
  simp only [induced,turn_twice,rot_mul,add_zero]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun k => chi j (turn 0 (rot k) b))

theorem induced_ne (j : Fin 5) (hj : j = 2 ∨ j = 3) : induced j ≠ 0 := by
  have hp : ∑ i, character j (rot i) ≠ 0 := by
    rcases hj with rfl|rfl <;> decide
  intro he
  have hh := congrFun he (0,1)
  simp only [induced,chi,turn_apply,mul_one,Pi.zero_apply] at hh
  exact hp (by exact_mod_cast hh)

theorem eig_plus {z w : Vec} {a : ℝ} (hz : eig a z) (hw : eig a w) (c : ℝ) :
    eig a (z + c • w) := by
  intro x
  have h : K (z + c • w) x = K z x + c * K w x := by
    simp only [K,Pi.add_apply,Pi.smul_apply,Complex.real_smul,Finset.sum_add_distrib,Finset.mul_sum]
  rw [h,hz,hw,Pi.add_apply,Pi.smul_apply,Complex.real_smul]
  ring

theorem trial_eig (u : Row) (h : central (-2) u) : eig (-2) (trial3 u) :=
  eig_plus (central_write h) (eig_R (eig_adj (central_write h))) _

theorem trial_ne {u : Row} (hu : u ≠ 0) : trial3 u ≠ 0 := by
  apply (sqMass_iff _).mp
  rw [mass_trial]
  exact add_pos_of_pos_of_nonneg (positive_mass hu)
    (mul_nonneg (sq_nonneg _) (sqMass_nn _))

theorem second_bounds :
    (-20059/10000) ≤ level 1000 0 ∧ level 1000 0 ≤ -2 := by
  have he : central 0 (induced 2) := by
    simpa only [show content 2 = 0 from rfl, Int.cast_zero] using induced_central 2
  have hw := induced_ne 2 (Or.inl rfl)
  have hn : 0 < sqMass (write (induced 2)) := by rw [write_norm];exact positive_mass hw
  constructor
  · exact lower ⟨_,central_write he,hn⟩ fun _ hz _ => pair_lower hz
  · refine (minimize (central_write he) ((sqMass_iff _).mp hn)).trans ((div_le_iff₀ hn).mpr ?_)
    rw [H,V_flat,kinetic_flat (induced_flat _),write_norm]
    exact le_of_eq (by ring)

theorem third_bound : level 1000 (-2) < -2006/1000 := by
  have he : central (-2) (induced 3) := by
    simpa only [show content 3 = -2 from rfl, Int.cast_neg,Int.cast_ofNat] using induced_central 3
  have hw := induced_ne 3 (Or.inr rfl)
  refine lt_of_le_of_lt (minimize (trial_eig _ he) (trial_ne hw))
    ((div_lt_iff₀ (positive_mass (trial_ne hw))).mpr ?_)
  exact third_upper (induced_flat _) he hw

theorem other_bounds :
    -197/100 ≤ level 1000 2 ∧ -197/100 ≤ level 1000 (-6) := by
  have ha : ∃ z, eig 2 z ∧ 0 < sqMass z := by
    simpa only [show content 1 = 2 from rfl,Int.cast_ofNat] using nonempty 1
  have hb : ∃ z, eig (-6) z ∧ 0 < sqMass z := by
    simpa only [show content 4 = -6 from rfl,Int.cast_neg,Int.cast_ofNat] using nonempty 4
  exact ⟨lower ha fun _ hz _ => not_flat (.inl rfl) hz,
    lower hb fun _ hz _ => not_flat (.inr rfl) hz⟩

end LSM.BH
