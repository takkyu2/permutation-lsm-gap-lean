module

public import Perm.Interval

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Seat

variable {N L : ℕ} [NeZero N] [NeZero L]

def mult (N : ℕ) [NeZero N] := (Fintype.card (P N) : ℝ) / N

def lift (i : ZMod N) (y : ZMod L → ZMod N → ℂ) : Vec N L :=
  fun z => y z.1 (z.2 i)

theorem mult_pos (N : ℕ) [NeZero N] : 0 < mult N := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold mult
  positivity

theorem seat_count {M : Type} [AddCommMonoid M] (i : ZMod N) (f : ZMod N → M) :
    N • (∑ p : P N, f (p i)) = Fintype.card (P N) • (∑ j, f j) := by
  have he (j : ZMod N) : ∑ p : P N, f (p j) = ∑ p : P N, f (p i) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ ?_
    intro p
    change f (p j) = f (p (Equiv.swap i j i))
    rw [Equiv.swap_apply_left]
  calc
    _ = ∑ j : ZMod N, ∑ p : P N, f (p j) := by
      simp only [he, Finset.sum_const,Finset.card_univ,ZMod.card]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Equiv.sum_comp,Finset.sum_const,Finset.card_univ]

theorem seat_sum (i : ZMod N) (f : ZMod N → ℝ) :
    (∑ p : P N, f (p i)) = mult N * ∑ j, f j := by
  have ht := seat_count i f
  rw [nsmul_eq_mul,nsmul_eq_mul] at ht
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [mult,div_mul_eq_mul_div,eq_div_iff hn,mul_comm,ht]

omit [NeZero L] in
theorem tag_lift (i : ZMod N) (x : Vec N L) :
    tag i x ↔ ∃ y : ZMod L → ZMod N → ℂ, x = lift i y ∧ ∀ h, ∑ j, y h j = 0 := by
  have he (y : ZMod L → ZMod N → ℂ) (h : ZMod L) :
      (∑ p, lift i y (h,p)) = 0 ↔ ∑ j, y h j = 0 := by
    have ht := seat_count i (y h)
    rw [nsmul_eq_mul,nsmul_eq_mul] at ht
    change (∑ p : P N, y h (p i)) = 0 ↔ _
    have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hp : (Fintype.card (P N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact ⟨fun hh => (mul_eq_zero.mp (ht.symm.trans (by rw [hh,mul_zero]))).resolve_left hp,
      fun hh => (mul_eq_zero.mp (ht.trans (by rw [hh,mul_zero]))).resolve_left hn⟩
  constructor
  · intro hx
    let y := fun h j => x (h,Equiv.swap i j)
    have hv : x = lift i y := by
      funext ⟨h,p⟩
      exact (hx h).2 p _ (by rw [Equiv.swap_apply_left])
    exact ⟨y,hv,fun h => (he y h).mp (by rw [← hv];exact (hx h).1)⟩
  · rintro ⟨y,rfl,hy⟩ h
    exact ⟨(he y h).mpr (hy h),fun p q hp => congrArg (y h) hp⟩

omit [NeZero L] in
theorem tag_iff (i : ZMod N) (x : Vec N L) :
    tag i x ↔ (∀ z, ∑ g, x (rel g z) = 0) ∧
      ∀ g : P N, g i = i → ∀ z, x (rel g z) = x z := by
  have he (z : Space N L) : ∑ g, x (rel g z) = ∑ q, x (z.1,q) :=
    Equiv.sum_comp (Equiv.mulLeft z.2) (fun q => x (z.1,q))
  constructor
  · intro h
    exact ⟨fun z => (he z).trans (h z.1).1,fun g hg z => (h z.1).2 _ _
      (by rw [Equiv.Perm.mul_apply,hg])⟩
  · rintro ⟨h1,h2⟩ h
    refine ⟨(he (h,1)).symm.trans (h1 _),?_⟩
    intro p q hp
    have hh := h2 (q⁻¹*p) (by rw [Equiv.Perm.mul_apply,hp];exact q.symm_apply_apply i) (h,q)
    simpa [rel] using hh

theorem lift_sq (i : ZMod N) (y : ZMod L → ZMod N → ℂ) :
    sqMass (lift i y) = mult N * ∑ h, sqMass (y h) := by
  rw [sqMass,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => seat_sum i (fun j => ‖y h j‖^2)

end LSM.Seat
