module

public import Perm.Distribution

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Pure

open Function
variable {M L : ℕ} [NeZero L]

open Relation

theorem shifted (x : X L) (i : Fin L) (a : ZMod L) :
    linked x (update x i a) := by
  suffices ∀ n : ℕ, linked x (update x i (x i + (n:ZMod L))) by
    simpa [ZMod.natCast_zmod_val] using this (a-x i).val
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero,update_eq_self]
    exact EqvGen.refl _
  | succ n ih =>
    refine EqvGen.trans _ _ _ ih (EqvGen.rel _ _ ⟨i,?_⟩)
    funext j
    by_cases he : j=i
    · subst j; simp [hop_apply,add_assoc]
    · simp [hop_apply,he]

theorem connected (x y : X L) : linked x y := by
  suffices ∀ S : Finset (Fin L), ∀ z : X L, (∀ i ∉ S, x i = z i) → linked x z from
    this Finset.univ y (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z h
    rw [show z = x by exact funext fun i => (h i (by simp)).symm]
    exact EqvGen.refl _
  | @insert i S hi ih =>
    intro z h
    refine EqvGen.trans _ _ _ (ih (update z i (x i)) ?_) ?_
    · intro j hj
      by_cases he : j=i
      · subst j; simp
      rw [update_of_ne he]
      exact h j (by simp [he,hj])
    · simpa [linked] using shifted (update z i (x i)) i (z i)

def disp (i : Fin L) (e : Moves L) : ℝ := if i = e.1 then 1 else 0
def hamiltonian (p : X L → ℝ) : Raw.Hopping (X L) (Moves L) where
  u e := e.2
  v e := hop e.1 e.2
  t _ := 1
  D := potential p
  pos _ := one_pos
  connected x y := by
    induction connected x y with
    | rel u v h => obtain ⟨i,rfl⟩ := h;exact EqvGen.rel _ _ ⟨(i,u),rfl,rfl⟩
    | refl => exact EqvGen.refl _
    | symm _ _ _ ih => exact EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih hj => exact EqvGen.trans _ _ _ ih hj

theorem energy_eq (p : X L → ℝ) (i : Fin L) (a : ℝ) :
    energy p i a = Raw.energy (hamiltonian p) (disp i) a := by
  funext z
  simp only [energy,Raw.energy,hamiltonian,Fintype.sum_prod_type,disp,mul_one]

theorem zero_eq (p : X L → ℝ) (i : Fin L) :
    energy p i 0 = Raw.energy (hamiltonian p) 0 0 := by
  rw [energy_eq]
  funext z
  simp [Raw.energy]

variable {p : X L → ℝ} (hp : ∀ x, 0 < p x)
include hp

theorem stationarity (q : X L → ℝ) :
    (∑ x, potential p x * p x * q x) =
      ∑ j, ∑ x, (p x * q (hop j x) + p (hop j x) * q x) := by
  have hi (x : X L) : potential p x * p x = ∑ i, (p (hop i x) + p ((hop i).symm x)) :=
    div_mul_cancel₀ _ (hp x).ne'
  simp only [hi,Finset.sum_mul,add_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,add_comm]
  congr 1
  symm
  exact Fintype.sum_equiv (hop j) _ _ fun x => by rw [Equiv.symm_apply_apply]

theorem baseline : Raw.E₀ (hamiltonian p) = 0 := by
  obtain ⟨u,hu,hm,he,hs⟩ := Raw.perron (hamiltonian p)
  have hh := hs p
  have hq := stationarity hp u
  have ht : 0 < ∑ x, u x * p x := Finset.sum_pos (fun x _ => mul_pos (hu x) (hp x))
    Finset.univ_nonempty
  have hw (j : Fin L) (x : X L) : u x * p (hop j x) + u (hop j x) * p x =
      p x * u (hop j x) + p (hop j x) * u x := by ring
  let b := Raw.E₀ (hamiltonian p)
  change (∑ x, (potential p x - b) * u x * p x) -
    ∑ e : Moves L, 1 * (u e.2 * p (hop e.1 e.2) + u (hop e.1 e.2) * p e.2) = 0 at hh
  rw [Fintype.sum_prod_type] at hh
  have hd (x : X L) : (potential p x - b) * u x * p x =
      potential p x * p x * u x - b * (u x * p x) := by ring
  simp only [hd,one_mul,hw,Finset.sum_sub_distrib,← Finset.mul_sum,hq] at hh
  exact (mul_eq_zero.mp (show b * (∑ x, u x * p x) = 0 by linarith only [hh])).resolve_right ht.ne'

theorem ground_equation : ∀ q, Raw.bil (hamiltonian p) p q = 0 := by
  intro q
  rw [Raw.bil,baseline hp,Fintype.sum_prod_type]
  simp only [sub_zero,hamiltonian,one_mul,stationarity hp,sub_self]

end LSM.Pure
