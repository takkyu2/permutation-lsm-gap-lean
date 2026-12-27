module

public import Perm.TwoRow

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]
variable {S : Finset I} {z u : Wave I}

theorem diff_sum (a b : I) (p : Sym I) : ∑ i, difference a b (p i) = 0 := by
  rw [Equiv.sum_comp p (difference a b)]
  simp [difference,Finset.sum_sub_distrib]

theorem one_seed {a b : I} (hab : a ≠ b) :
    hook a b ≠ 0 ∧ ST (hook a b) := by
  have hu : uses {a} (hook a b) := fun p q h => by rw [hook,hook,h a (by simp)]
  have hh : harmonic {a} (hook a b) := by
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    funext p
    simp only [eraseSum,Finset.erase_singleton,Finset.compl_empty,Finset.sum_apply,
      right,hook,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Pi.zero_apply]
    exact diff_sum _ _ _
  exact ⟨fun h => by have := congrFun h 1; simp [hook,difference,hab] at this,
    harmonic_ns hh (i := a) (by simp),a,hu⟩

theorem balanced {a c : I} (hac : a ≠ c) (f g : I → ℂ)
    (hf : ∀ p : Sym I, ∑ i, f (p i) = 0) (hg : ∀ p : Sym I, ∑ i, g (p i) = 0)
    (hd : ∀ x, f x * g x = 0) :
    eraseSum {a,c} a (fun p => f (p a) * g (p c) + g (p a) * f (p c)) = 0 := by
  funext p
  let h := fun j => f (p j) * g (p c) + g (p j) * f (p c)
  have ht : ∑ j,h j = 0 := by
    simp only [h,Finset.sum_add_distrib,← Finset.sum_mul,hf,hg,zero_mul,add_zero]
  rw [← Finset.sum_add_sum_compl {c},Finset.sum_singleton,
    show h c = 0 by simp [h,hd,mul_comm (g (p c))],zero_add] at ht
  rw [eraseSum,Finset.sum_apply,show ({a,c} : Finset I).erase a = {c} by simp [hac]]
  refine Eq.trans ?_ ht
  refine Finset.sum_congr rfl fun j hj => ?_
  have hc : c ≠ j := Ne.symm (by simpa using hj)
  simp only [right,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hac.symm hc,h]

theorem pair_seed {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    square a b c d ≠ 0 ∧ Pair (square a b c d) := by
  have hd (x) : difference a b x * difference c d x = 0 := by
    by_cases h : x = a
    · subst x; simp [difference,hac,had]
    by_cases h' : x = b
    · subst x; simp [difference,hbc,hbd]
    simp [difference,h,h']
  refine ⟨?_,a,c,hac,?_,?_,?_⟩
  · intro h;have := congrFun h 1
    simp [square,difference,hab,hac,had,hcd] at this
  · intro p q h
    rw [square,square,h a (by simp),h c (by simp)]
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl
    · exact balanced hac _ _ (diff_sum _ _) (diff_sum _ _) hd
    · rw [Finset.pair_comm]
      have he : square a b i d = square i d a b := by funext p;rw [square,square];ring
      rw [he]
      exact balanced hac.symm _ _ (diff_sum _ _) (diff_sum _ _) (fun x => by rw [mul_comm];exact hd x)
  · funext p
    simp only [right,square,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    ring

theorem mapped {m : ℕ} (hz : twoRow m z) {T : Module.End ℂ (Wave I)}
    (h : intertwines T) : twoRow m (T z) := by
  obtain ⟨S,hm,hf,hh⟩ := hz
  refine ⟨S,hm,fun g hg => by rw [← h,hf _ hg],?_⟩
  intro i hi
  have he := congrArg T (hh i hi)
  rw [eraseSum,map_sum,map_zero] at he
  unfold intertwines at h
  simpa only [eraseSum,h] using he

end LSM.Ring
