module

public import Perm.BHStrict

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function Relation

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem signed_swap : ∀ (s : G) (a b : I), a ≠ b →
    character 4 (s * Equiv.swap a b) = -character 4 s := by decide

theorem signed (s : G) : character 4 s = (Equiv.Perm.sign s : ℤ) := by
  refine s.swap_induction_on' ?_ ?_
  · rw [Equiv.Perm.sign_one]; rfl
  intro g a b h ih
  rw [signed_swap g a b h,ih,map_mul,Equiv.Perm.sign_swap h]
  simp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem pair_count : ∀ s : G, character 2 s = (fixedTwo s:ℤ) - fixed s := by decide

theorem characters (s : G) :
    character 0 s = 1 ∧ character 1 s = (fixed s:ℤ)-1 ∧
    character 2 s = (fixedTwo s:ℤ)-fixed s ∧
    character 3 s = (Equiv.Perm.sign s:ℤ) * character 1 s ∧
    character 4 s = (Equiv.Perm.sign s:ℤ) :=
  ⟨rfl,rfl,pair_count s,by rw [← signed];rfl,signed s⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
theorem row_orth : ∀ j k, (∑ s, character j s * character k s) =
    if j = k then (24:ℤ) else 0 := by decide

theorem proj_mul (i j : Fin 5) (z : Vec) :
    proj i (proj j z) = if i = j then proj j z else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact (projection _ _).mp (proj_eig _ _)
  rw [ite_eq_right h]
  let u := proj i (proj j z)
  have he : dot u (proj j z) = 0 := orth (proj_eig _ _) (proj_eig _ _) (distinct h)
  rw [extract i (proj_eig _ _)] at he
  change dot u u = 0 at he
  rw [dot_self] at he
  by_contra hne
  exact (positive_mass hne).ne' he

end LSM.BH
