module

public import Perm.Raw

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable (H : Hopping V A)

omit [Nonempty V] in
theorem bil_sq (p : V → ℝ) :
    bil H p p = energy H 0 0 (amp p) - E₀ H * sqMass (amp p) := by
  rw [bil,amp_energy,amp_mass,sub_right_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

omit [Nonempty V] in
theorem expands (p q : V → ℝ) (s : ℝ) :
    bil H (p+s • q) (p+s • q) = bil H p p + 2*s*bil H p q + s^2*bil H q q := by
  have he (x y u v r w : ℝ) : x-y + 2*s*(u-v) + s^2*(r-w) =
      (x+2*s*u+s^2*r) - (y+2*s*v+s^2*w) := by ring
  simp only [bil,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem bil_nn (p : V → ℝ) : 0 ≤ bil H p p := by
  rw [bil_sq,sub_nonneg]
  exact (least H 0 0).1 _

theorem stationarity (p : V → ℝ) (hp : bil H p p = 0) (q : V → ℝ) : bil H p q = 0 := by
  have hq := bil_nn H q
  have hpos : 0 < bil H q q + 1 := by linarith
  let r := -bil H p q / (bil H q q + 1)
  have hr : r * (bil H q q + 1) = -bil H p q := div_mul_cancel₀ _ hpos.ne'
  have hh := bil_nn H (p+r • q)
  rw [expands,hp,← neg_eq_iff_eq_neg.mpr hr] at hh
  have hs : r^2 * (bil H q q + 2) ≤ 0 := by linarith only [hh]
  have hz : r^2 ≤ 0 := le_of_mul_le_mul_right (by simpa only [zero_mul] using hs) (show 0 < bil H q q + 2 by linarith)
  have h0 := sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))
  rw [h0,zero_mul] at hr
  exact neg_eq_zero.mp hr.symm

omit [Nonempty V] in
theorem edge_maximum (p : V → ℝ) (hn : ∀ i, 0 ≤ p i) (h : ∀ q, bil H p q = 0)
    (e : A) : p (H.u e) = 0 ↔ p (H.v e) = 0 := by
  have aux (i : V) (hi : p i = 0) :
      p (H.u e) * (if H.v e = i then 1 else 0) +
      p (H.v e) * (if H.u e = i then 1 else 0) = 0 := by
    let q := fun j => if j = i then (1:ℝ) else 0
    have hq (j) : 0 ≤ q j := by unfold q; split <;> norm_num
    have he : (∑ j, (H.D j - E₀ H) * p j * q j) = 0 := by simp [q,mul_ite,hi]
    have hh := h q
    rw [bil,he,zero_sub,neg_eq_zero] at hh
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun d _ => mul_nonneg (H.pos d).le (add_nonneg
        (mul_nonneg (hn _) (hq _)) (mul_nonneg (hn _) (hq _))))).mp hh e (Finset.mem_univ _)
    exact (mul_eq_zero.mp hz).resolve_left (H.pos e).ne'
  exact ⟨fun hu => by simpa [hu] using aux _ hu,fun hv => by simpa [hv] using aux _ hv⟩

theorem perron :
    ∃ p, (∀ i, 0 < p i) ∧ (∑ i, (p i)^2) = 1 ∧
      energy H 0 0 (amp p) = E₀ H ∧ ∀ q, bil H p q = 0 := by
  obtain ⟨p,hn,hm,he⟩ := nonnegative_ground H
  have hs := stationarity H p (by rw [bil_sq,amp_mass,he,hm,mul_one,sub_self])
  have hh (i j : V) : p i = 0 ↔ p j = 0 := by
    induction H.connected i j with
    | rel i j h => obtain ⟨e,rfl,rfl⟩ := h; exact edge_maximum H p hn hs e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  refine ⟨p,fun i => lt_of_le_of_ne (hn i) ?_,hm,he,hs⟩
  intro hi
  have hz (j) := (hh i j).mp hi.symm
  simp [hz] at hm

end LSM.Raw
