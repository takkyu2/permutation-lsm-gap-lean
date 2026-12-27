module

public import Perm.Bose

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem regular : ∀ s : G,
    (∑ j, dim j * character j s) = if s = 1 then 24 else 0 := by decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem character_product : ∀ (j : Fin 5) (s : G),
    ∑ i, character j (tr i * s) = content j * character j s := by decide

theorem character_one : ∀ j, character j 1 = dim j := by decide

theorem tr_tr : ∀ i, tr i * tr i = 1 := by decide

theorem proj_eig (j : Fin 5) (z : Vec) : eig (content j) (proj j z) := by
  intro x
  have h (i : Fin 6) :
      ∑ s : G, (character j s : ℂ) * z ((x ∘ tr i) ∘ s) =
      ∑ s : G, (character j (tr i * s) : ℂ) * z (x ∘ s) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (tr i)) _ _ ?_
    intro s
    rw [Equiv.coe_mulLeft,← mul_assoc,tr_tr,one_mul]
    rfl
  have he (s : G) : ∑ i, (character j (tr i * s):ℂ) =
      (content j:ℂ) * (character j s : ℂ) := by exact_mod_cast character_product j s
  simp only [K,proj,h,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,he,mul_assoc,← Finset.mul_sum]
  push_cast
  ring

theorem complete (z : Vec) : ∑ j, proj j z = z := by
  funext x
  have he (s : G) : (∑ j, (dim j:ℂ) * (character j s:ℂ)) = if s = 1 then 24 else 0 := by
    have h := congrArg (fun k : ℤ => (k:ℂ)) (regular s)
    push_cast at h
    simpa using h
  simp only [Finset.sum_apply,proj,div_mul_eq_mul_div,← Finset.sum_div,Finset.mul_sum,
    ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,he,ite_mul,zero_mul,Fintype.sum_ite_eq']
  change 24 * z x / 24 = z x
  ring

theorem proj_boson (z : Vec) : proj 0 z = 0 ↔ ns z := by
  have hh (x : X) : proj 0 z x = 1/24 * ∑ s : G, z (x ∘ s) := by
    simp only [proj,show dim 0 = 1 from rfl,show ∀ s, character 0 s = 1 from fun _ => rfl,
      Int.cast_one,one_mul]
  simp [funext_iff,ns,hh]

end LSM.BH
