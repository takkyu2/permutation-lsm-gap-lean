module

public import Perm.Rayleigh

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

/-- Count pairs on a site by the Boolean pattern of its occupied labels. -/
theorem pairs_on_site : ∀ b : I → Bool,
    (∑ j, if b (pairs j).1 && b (pairs j).2 then 1 else 0) =
      Nat.choose (∑ i, if b i then 1 else 0) 2 := by decide

theorem density_hits (x : X) :
    hits x = ∑ a : Site, Nat.choose (∑ i, if x i = a then 1 else 0) 2 := by
  have ht (a : Site) :
      Nat.choose (∑ i, if x i = a then 1 else 0) 2 =
        ∑ j, if x (pairs j).1 = a ∧ x (pairs j).2 = a then 1 else 0 := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using
      (pairs_on_site (fun i => decide (x i = a))).symm
  simp_rw [ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (x (pairs j).1)]
  · simp [eq_comm]
  · intro a _ h
    simp [Ne.symm h]
  · simp

end LSM.BH
