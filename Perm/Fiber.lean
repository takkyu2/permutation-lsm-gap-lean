module

public import Perm.SeatGap

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Fiber

open Function
variable {I D : Type} [DecidableEq I] [Fintype I] [Fintype D] [Nonempty D]

abbrev Vec (I D : Type) := (I → D) → ℂ
def avg (i : I) (z : Vec I D) : Vec I D :=
  fun p => mean (fun a => z (update p i a))

omit [Fintype I] [Fintype D] [Nonempty D] in
def switch (i : I) : Sym ((I → D) × D) where
  toFun u := (update u.1 i u.2, u.1 i)
  invFun u := (update u.1 i u.2, u.1 i)
  left_inv u := by simp
  right_inv u := by simp

omit [Nonempty D] in
theorem sum_update {M : Type} [AddCommMonoid M] (i : I) (f : (I → D) → M) :
    (∑ p, ∑ a, f (update p i a)) = Fintype.card D • ∑ p, f p := by
  have he := Equiv.sum_comp (switch (D := D) i) (fun x => f x.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simpa only [switch, Equiv.coe_fn_mk,Finset.sum_const,Finset.card_univ,Finset.sum_nsmul] using he

omit [Nonempty D] in
theorem channel {M : Type} [AddCommMonoid M] (i : I) (f : D → M) :
    Fintype.card D • ∑ p : I → D, f (p i) = Fintype.card (I → D) • ∑ a, f a := by
  rw [← sum_update i]
  simp only [update_self,Finset.sum_const,Finset.card_univ]

omit [Fintype I] [Nonempty D] in
theorem avg_update (i : I) (z : Vec I D) (p : I → D) (a : D) :
    avg i z (update p i a) = avg i z p := by
  simp only [avg,update_idem]

omit [Fintype I] [Nonempty D] in
theorem commute (i j : I) (z : Vec I D) : avg i (avg j z) = avg j (avg i z) := by
  by_cases h : i = j
  · rw [h]
  funext p
  simp only [avg,mean,smul_eq_mul,← Finset.mul_sum,update_comm h]
  rw [Finset.sum_comm]

omit [Fintype I] [Nonempty D] in
theorem avg_sub (i : I) (z y : Vec I D) :
    avg i (z-y) = avg i z - avg i y := by
  funext p
  simp [avg,mean,Finset.sum_sub_distrib,mul_sub]

theorem total_avg (i : I) (z : Vec I D) : ∑ p, avg i z p = ∑ p, z p := by
  simp only [avg,mean,smul_eq_mul,← Finset.mul_sum,sum_update i z,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero) _

omit [Fintype I] in
theorem centered (i : I) (z : Vec I D) (p : I → D) :
    ∑ a, (z - avg i z) (update p i a) = 0 := by
  simp only [Pi.sub_apply,avg_update,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  simp only [avg,mean,smul_eq_mul,mul_inv_cancel_left₀
    (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card D:ℂ) ≠ 0),sub_self]

theorem py (i : I) (z : Vec I D) :
    sqMass z = sqMass (avg i z) + sqMass (z - avg i z) := by
  let w := z - avg i z
  have h : ∑ p, ⟪avg i z p,w p⟫_ℂ = 0 := by
    apply mul_left_cancel₀ (show (Fintype.card D:ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
    rw [mul_zero,← nsmul_eq_mul,← sum_update i]
    simp only [avg_update,← inner_sum,w,centered,inner_zero_right,Finset.sum_const_zero]
  have hh (p : I → D) : z p = avg i z p + w p := by simp [w]
  change _ = _ + sqMass w
  unfold sqMass
  conv_lhs => enter [2,p]; rw [hh p,norm_add_sq (𝕜 := ℂ)]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,h,map_zero,
    mul_zero,add_zero]

theorem contraction (i : I) (z : Vec I D) : sqMass (avg i z) ≤ sqMass z := by
  rw [py i z]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem variance (z : Vec I D) (hz : ∑ p, z p = 0) :
    sqMass z ≤ ∑ i, sqMass (z - avg i z) := by
  suffices ∀ S : Finset I, (∀ p q, (∀ i ∈ S, p i = q i) → z p = z q) →
      sqMass z ≤ ∑ i ∈ S, sqMass (z - avg i z) from
    this Finset.univ fun _ _ h => congrArg z (funext fun i => h i (Finset.mem_univ _))
  intro S
  induction S using Finset.induction_on generalizing z with
  | empty =>
    intro h
    have he : z = 0 := by
      funext p
      have hh (q : I → D) := h q p (by simp)
      conv_lhs at hz => enter [2,q]; rw [hh q]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
    simp [he,sqMass]
  | @insert i S hi ih =>
    intro h
    have hh (p q : I → D) (hp : ∀ j ∈ S, p j = q j) : avg i z p = avg i z q := by
      unfold avg
      congr 1
      funext a
      apply h
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp
      · have hji : j ≠ i := fun he => hi (he ▸ hj)
        simp [update_of_ne hji,hp _ hj]
    have hb := ih (avg i z) ((total_avg i z).trans hz) hh
    rw [py i z, Finset.sum_insert hi,add_comm]
    refine add_le_add le_rfl (hb.trans (Finset.sum_le_sum ?_))
    intro j _
    rw [commute j i,← avg_sub]
    exact contraction i _

end LSM.Fiber
