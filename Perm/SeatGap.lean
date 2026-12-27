module

public import Perm.Seat

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Seat

variable {N L : ℕ} [NeZero N] [NeZero L]

theorem swap_energy {I : Type} [Fintype I] [DecidableEq I] (a b : I) (z : I → ℂ) :
    ∑ j, ‖z (Equiv.swap a b j) - z j‖^2 = 2 * ‖z b - z a‖^2 := by
  by_cases he : a = b
  · subst b; simp
  have ht (j : I) : ‖z (Equiv.swap a b j) - z j‖^2 =
      (if j = a then ‖z b - z a‖^2 else 0) + (if j = b then ‖z b - z a‖^2 else 0) := by
    by_cases h : j = a
    · subst j; simp [he]
    by_cases k : j = b
    · subst j; simp [h,norm_sub_rev (z a) (z b)]
    simp [h,k,Equiv.swap_apply_of_ne_of_ne h k]
  simp only [ht,Finset.sum_add_distrib,Fintype.sum_ite_eq',two_mul]

theorem lift_energy (i : ZMod N) (y : ZMod L → ZMod N → ℂ) :
    exchange i 0 (lift i y) = mult N * ∑ h, Path.line (y h) := by
  have he (h : ZMod L) (n : ℕ) :
      ∑ p : P N, ‖lift i y (slide n (h,p)) - lift i y (h,p)‖^2 =
      mult N * (2 * ‖y h ((n:ZMod N)+1) - y h n‖^2) := by
    rw [← swap_energy]
    exact seat_sum i (fun j => ‖y h (Equiv.swap (n:ZMod N) (n+1) j) - y h j‖^2)
  simp only [exchange,zero_mul,cis_zero,one_mul,Fintype.sum_prod_type,he]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,Path.line]
  ring

theorem H_nn (i : ZMod N) {J v : ℝ} (hj : 0 ≤ J) (hv : 0 ≤ v)
    (a : ℝ) (x : Vec N L) : 0 ≤ H i J v a x := by
  unfold H exchange rotation
  exact add_nonneg (mul_nonneg hj (div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)))
    (mul_nonneg hv (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem tag_lower {i : ZMod N} {J v : ℝ} {x : Vec N L} (hj : 0 ≤ J) (hv : 0 ≤ v)
    (hx : tag i x) : J * dispersion (k (N+N)) * sqMass x ≤ H i J v 0 x := by
  obtain ⟨y,rfl,hy⟩ := (tag_lift i x).mp hx
  rw [H,lift_sq,lift_energy]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun h _ => Path.path_bound (y h) (hy h)
  rw [← Finset.mul_sum] at ht
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hv
    (show 0 ≤ rotation 0 (lift i y) from Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (mult_pos N).le) hj using 1
  ring

theorem exact_gap (hn : 1 < N) (i : ZMod N) {J v : ℝ} (hj : 0 ≤ J) (hv : 0 ≤ v)
    (L : ℕ) [NeZero L] :
    gap L i J v = 2 * J * (1 - Real.cos (Real.pi / N)) := by
  have hk : k (N+N) = Real.pi / N := by
    unfold k
    push_cast
    rw [← two_mul, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [show 2 * J * (1 - Real.cos (Real.pi / N)) = J * dispersion (k (N+N)) by
    rw [dispersion,hk]; ring]
  obtain ⟨hs,h0,he⟩ := Path.path_mode hn
  let y : ZMod L → ZMod N → ℂ := fun _ => Path.mode N
  have ht : tag i (lift i y) := (tag_lift i _).mpr ⟨y,rfl,fun _ => hs⟩
  have hw : 0 < sqMass (lift i y) := by
    rw [lift_sq]
    exact mul_pos (mult_pos N) (Finset.sum_pos (fun _ _ => positive_mass h0)
      Finset.univ_nonempty)
  apply le_antisymm
  · refine (trial (H_nn i hj hv 0) ht hw).trans ((div_le_iff₀ hw).mpr ?_)
    have hr : rotation 0 (lift i y) = 0 := by simp [rotation,lift,y,shift]
    rw [H,hr,lift_energy,lift_sq]
    simp only [y,he,← Finset.mul_sum]
    exact le_of_eq (by ring)
  · exact lower ⟨_,ht,hw⟩ fun _ h _ => tag_lower hj hv h

end LSM.Seat
