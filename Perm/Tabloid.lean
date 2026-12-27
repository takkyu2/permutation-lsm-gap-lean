module

public import Perm.Stable

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]
variable {S : Finset I} {z u : Wave I}

def outside (S : Finset I) (g : Sym I) := S.filter (fun i => g i ∉ S)

theorem fewer {g : Sym I} {i j : I} (hi : i ∈ outside S g)
    (hj : j ∈ (S.erase i)ᶜ) (hg : g j ∈ S) :
    (outside S (g * Equiv.swap i j)).card < (outside S g).card := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
  have hs : j ∉ S := by
    intro h
    exact Finset.mem_compl.mp hj (Finset.mem_erase.mpr
      ⟨fun hji => h2 (hji ▸ hg),h⟩)
  refine Finset.card_lt_card ⟨?_,?_⟩
  · intro a ha
    obtain ⟨hx,hy⟩ := Finset.mem_filter.mp ha
    have hn : a ≠ i := by
      intro h; subst a; exact hy (by simpa using hg)
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hn (show a ≠ j from fun h => hs (h ▸ hx))] at hy
    exact Finset.mem_filter.mpr ⟨hx,hy⟩
  · intro h
    have hn := (Finset.mem_filter.mp (h hi)).2
    exact hn (by simpa using hg)

omit [Fintype I] in
theorem change_outside {a b : I} (ha : a ∉ S) (hb : b ∉ S) :
    holds S (Equiv.swap a b) := by
  intro i hi
  rwa [Equiv.swap_apply_of_ne_of_ne (show i ≠ a from fun e => ha (e ▸ hi))
    (show i ≠ b from fun e => hb (e ▸ hi))]

/-- A coefficient, invariant on the left and harmonic on the right, is
determined by its values on the set stabilizer. -/
theorem coefficient_zero {F : Sym I → ℂ}
    (hh : ∀ p (i : I), i ∈ S → (∑ j ∈ (S.erase i)ᶜ, F (p * Equiv.swap i j)) = 0)
    (hl : ∀ h, holds S h → ∀ p, F (h*p) = F p) (hz : ∀ g, holds S g → F g = 0)
    (g : Sym I) : F g = 0 := by
  suffices ∀ n, ∀ p, (outside S p).card = n → F p = 0 from this _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp
    by_cases he : holds S p
    · exact hz p he
    unfold holds at he
    push Not at he
    obtain ⟨i,hi,hi'⟩ := he
    let T := (S.erase i)ᶜ
    have hu : ∀ j ∈ T, F (p * Equiv.swap i j) = if p j ∉ S then F p else 0 := by
      intro j hj
      rw [ite_not]
      split
      · rename_i h
        exact ih _ ((fewer (Finset.mem_filter.mpr ⟨hi,hi'⟩) hj h).trans_eq hp) _ rfl
      · rename_i h
        rw [← commute]
        exact hl _ (change_outside hi' h) p
    have hx := hh p i hi
    rw [Finset.sum_congr rfl hu,← Finset.sum_filter] at hx
    have hm : 0 < (T.filter (fun j => p j ∉ S)).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨by simp [T],hi'⟩⟩
    rw [Finset.sum_const,nsmul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left (by exact_mod_cast hm.ne')

end LSM.Ring
