module

public import Perm.FourLevels
public import Perm.Table

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function
open LSM.Ring (Small four)

def fiberWave (z : Vec) (x : X) : Small := fun g => z (x ∘ g)
def twisted (u : Small) : Small := fun g => (character 4 g : ℂ) * u g

theorem on_orbits (a : ℝ) (z : Vec) :
    eig a z ↔ ∀ x : X, four a (fiberWave z x) :=
  ⟨fun h x g => h (x ∘ g),fun h x => h x 1⟩

theorem constant_six (u : Small) :
    four 6 u ↔ ∀ g, u g = u 1 := by
  constructor
  · intro h
    apply (Ring.only_constants (c := 1) zero_lt_one zero_lt_one u).mp
    have hl : Ring.left 1 u = u := by funext g; rw [Ring.left,one_mul]
    rw [Ring.H,Ring.cycle,hl,sub_self,sqMass_zero,Ring.four_exchange h]
    ring
  · intro h g
    rw [h g]
    rw [show (fun j => u (g * tr j)) = (fun _ => u 1) from funext fun j => h _]
    norm_num

theorem sign_twice (u : Small) : twisted (twisted u) = u := by
  have he : ∀ g, character 4 g * character 4 g = 1 := by decide
  funext g
  rw [twisted,twisted,← mul_assoc,← Int.cast_mul,he,Int.cast_one,one_mul]

theorem twisted_four {a : ℝ} {u : Small} (h : four a u) : four (-a) (twisted u) := by
  intro g
  have hs (j) : character 4 (g * tr j) = -character 4 g :=
    signed_swap g _ _ ((show ∀ i, (pairs i).1 ≠ (pairs i).2 by decide) j)
  simp only [twisted,hs,Int.cast_neg,← Finset.mul_sum]
  rw [h g]
  push_cast
  ring

theorem twisted_iff (a : ℝ) (u : Small) : four (-a) u ↔ four a (twisted u) := by
  constructor
  · intro h
    simpa only [neg_neg] using twisted_four h
  · intro h
    simpa only [sign_twice] using twisted_four h

theorem sectors (z : Vec) :
    (eig 6 z ↔ ∀ x : X, ∀ g : G, z (x ∘ g) = z x) ∧
    (eig 2 z ↔ ∀ x : X, (fun g : G => z (x ∘ g)) ∈ Ring.sector Ring.ST) ∧
    (eig 0 z ↔ ∀ x : X, (fun g : G => z (x ∘ g)) ∈ Ring.sector Ring.Pair) ∧
    (eig (-2) z ↔ ∀ x : X,
      (fun g : G => (character 4 g : ℂ) * z (x ∘ g)) ∈ Ring.sector Ring.ST) ∧
    (eig (-6) z ↔ ∀ x : X, ∀ g : G, (character 4 g : ℂ) * z (x ∘ g) = z x) := by
  simp only [on_orbits,twisted_iff,constant_six,Ring.four_st,Ring.four_pair]
  refine ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,?_⟩
  have he (x) : twisted (fiberWave z x) 1 = z x := by
    rw [twisted,show character 4 1 = 1 from rfl,Int.cast_one,one_mul]
    rfl
  simp only [he]
  exact Iff.rfl

end LSM.BH
