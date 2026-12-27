module

public import Perm.Routes

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

def orbit (t : ZMod 20) := turn (t.val:Site) (rot (-(Fin.ofNat 4 t.val)))
def flat (u : Row) := ∀ (a : Site) (i : I) (b : Board), u (turn a (rot i) b) = u b
def part (u : Row) (b : Board) := (20:ℂ)⁻¹ * ∑ t, u (orbit t b)
def rem (u : Row) := u - part u

theorem turn_apply (a : Site) (s : G) (b : Board) :
    turn a s b = (b.1+a,s*b.2) := rfl

theorem turn_twice (a c : Site) (s t : G) (b : Board) :
    turn a s (turn c t b) = turn (c+a) (s*t) b := by
  simp only [turn_apply,add_assoc,mul_assoc]

theorem rot_mul (j i : I) : rot i * rot j = rot (j+i) := by
  apply Equiv.ext
  intro k
  exact add_assoc k j i

theorem orbit_sum (s t : ZMod 20) (b : Board) :
    orbit s (orbit t b) = orbit (t+s) b := by
  have he : ∀ s t : ZMod 20,
      (t.val:Site) + s.val = ((t+s).val:Site) ∧
      -(Fin.ofNat 4 t.val) + -(Fin.ofNat 4 s.val) = -(Fin.ofNat 4 (t+s).val) := by decide
  simp only [orbit,turn_twice,rot_mul,(he s t).1,(he s t).2]

theorem orbit_one (b : Board) : orbit 1 b = next b := rfl
theorem prev_next (b : Board) : prev (next b) = b := by
  rw [prev,next,turn_twice,rot_mul,neg_add_cancel,add_neg_cancel,
    show rot 0 = 1 by decide]
  simp [turn_apply]

theorem projected (u : Row) : flat (part u) := by
  intro a i b
  have ht : ∀ (a : Site) (i : I), ∃ t : ZMod 20, (t.val:Site) = a ∧ -(Fin.ofNat 4 t.val) = i := by decide
  obtain ⟨t,rfl,rfl⟩ := ht a i
  change part u (orbit t b) = _
  simp only [part,orbit_sum]
  exact congrArg ((20:ℂ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addLeft t) (fun s => u (orbit s b)))

theorem rem_zero (u : Row) (b : Board) : ∑ t, rem u (orbit t b) = 0 := by
  have hh (t) : part u (orbit t b) = part u b := projected u _ _ b
  simp only [rem,Pi.sub_apply,hh,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ZMod.card,nsmul_eq_mul]
  unfold part
  norm_num
  ring

theorem orthogonal (u : Row) : dot (part u) (rem u) = 0 := by
  have hh (t) : dot (part u) (rem u ∘ orbit t) = dot (part u) (rem u) := by
    have he : part u ∘ orbit t = part u := funext fun b => projected u _ _ b
    exact (congrArg (fun x => dot x (rem u ∘ orbit t)) he.symm).trans (dot_isometry _ _ _)
  have he : (∑ t, rem u ∘ orbit t) = 0 := by
    funext b; rw [Finset.sum_apply]; exact rem_zero u b
  have ht := dot_sum (part u) (fun t => rem u ∘ orbit t)
  rw [he] at ht
  simp only [hh,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at ht
  have h0 : dot (part u) 0 = 0 := by simp [dot]
  rw [h0] at ht
  norm_num at ht
  linarith

theorem split_row (u : Row) : part u + rem u = u := by simp [rem]

theorem row_mass (u : Row) : sqMass u = sqMass (part u) + sqMass (rem u) := by
  have h := norm_plus (part u) (rem u)
  simpa [split_row,orthogonal] using h

end LSM.BH
