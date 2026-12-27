module

public import Perm.Motion

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM

theorem positive_mass {ι : Type} [Fintype ι] {z : ι → ℂ} (hz : z ≠ 0) :
    0 < sqMass z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩

theorem sqMass_smul {ι : Type} [Fintype ι] (z : ι → ℂ) (c : ℂ) :
    sqMass (c • z) = ‖c‖^2 * sqMass z := by
  simp [sqMass, mul_pow, Finset.mul_sum]

theorem disp_nonneg (x : ℝ) : 0 ≤ dispersion x := by
  rw [dispersion]
  linarith [Real.cos_le_one x]

theorem disp_le (x : ℝ) : dispersion x ≤ x^2 :=
  (phase_distance x).symm.le.trans (phase_bound x)

namespace Cyclic
open ZMod AddChar
variable {N : ℕ} [NeZero N]

theorem char_one (N : ℕ) [NeZero N] :
    stdAddChar (1 : ZMod N) = cis (k N) := by
  have h := stdAddChar_coe (N := N) 1
  rw [Int.cast_one] at h
  rw [h,cis,k]
  push_cast
  congr 1
  ring

theorem char_sum (hn : 1 < N) : ∑ i : ZMod N, stdAddChar i = 0 := by
  apply sum_eq_zero_of_ne_one
  intro h
  have h1 : (1 : ZMod N) ≠ 0 := by
    let _ : Fact (1 < N) := ⟨hn⟩
    exact one_ne_zero
  apply h1
  apply injective_stdAddChar
  rw [h]; rfl

theorem fourier_shift (z : ZMod N → ℂ) (r : ZMod N) :
    dft (fun j => z (j+1)) r = stdAddChar r * dft z r := by
  rw [dft_apply,dft_apply,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ ?_
  intro j
  simp only [Equiv.coe_addRight,smul_eq_mul,← mul_assoc,← map_add_eq_mul]
  rw [show r + -((j+1)*r) = -(j*r) by ring]

theorem parseval (z : ZMod N → ℂ) : sqMass (dft z) = N * sqMass z := by
  apply Complex.ofReal_injective
  rw [sqMass,sqMass,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp only [← conj_sq]
  conv_lhs =>
    enter [2,r,1]
    rw [dft_apply,map_sum]
  simp only [smul_eq_mul,Finset.sum_mul,map_mul,← map_neg_eq_conj,neg_neg]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have ht : ∑ r, stdAddChar (j*r) * dft z r = (N:ℂ) * z j := by
    have he := congrFun (dft_dft z) (-j)
    rw [dft_apply,neg_neg] at he
    simpa only [mul_neg,neg_neg,mul_comm _ j,smul_eq_mul] using he
  calc
    _ = conj (z j) * ∑ r, stdAddChar (j*r) * dft z r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [ht];ring

theorem transform (a : ℝ) (z : ZMod N → ℂ) (j : ZMod N) :
    dft (fun i => cis a * z (i+1) - z i) j =
    (cis (a + angle j) - 1) * dft z j := by
  change dft ((fun i => cis a * z (i + 1)) - z) j = _
  rw [map_sub,Pi.sub_apply,dft_const_mul (cis a) (fun i => z (i+1))]
  change cis a * dft (fun i => z (i+1)) j - dft z j = _
  rw [fourier_shift z,char_val,cis_add]
  ring

theorem diagonal (a : ℝ) (z : ZMod N → ℂ) :
    N * cost a z = ∑ j, dispersion (a + angle j) * ‖dft z j‖^2 := by
  change (N:ℝ) * sqMass (fun i => cis a * z (i+1) - z i) = _
  rw [← parseval,sqMass]
  apply Finset.sum_congr rfl
  intro j _
  rw [transform,norm_mul,mul_pow,phase_distance,dispersion]

theorem cost_bound (a b : ℝ) (z : ZMod N → ℂ)
    (h : ∀ j : ZMod N, dft z j ≠ 0 → b ≤ dispersion (a + angle j)) :
    b * sqMass z ≤ cost a z := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  rw [mul_left_comm,← parseval,diagonal,sqMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hz : dft z j = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (h j hz) (sq_nonneg _)

theorem sector_bound {r t : ℝ} (hp : 0 ≤ r) (hl : r ≤ t) (hr : t ≤ 2 * Real.pi - r) :
    dispersion r ≤ dispersion t := by
  unfold dispersion
  by_cases h : t ≤ Real.pi
  · linarith [Real.cos_le_cos_of_nonneg_of_le_pi hp h hl]
  · have he := Real.cos_le_cos_of_nonneg_of_le_pi hp
      (show 2 * Real.pi - t ≤ Real.pi by linarith) (show r ≤ 2 * Real.pi - t by linarith)
    rw [Real.cos_two_pi_sub] at he
    linarith

theorem k_pos (N : ℕ) [NeZero N] : 0 < k N := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold k
  positivity

theorem angles {j : ZMod N} (hj : j ≠ 0) :
    k N ≤ angle j ∧ angle j ≤ 2 * Real.pi - k N := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : (1:ℝ) ≤ j.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt (val_eq_zero j).mp hj)
  have h2 : (j.val:ℝ) + 1 ≤ N := by exact_mod_cast val_lt j
  have he : k N * N = 2 * Real.pi := by rw [k,div_mul_cancel₀ _ hn]
  unfold angle
  exact ⟨le_mul_of_one_le_right (k_pos N).le h1,by
    linarith only [he,mul_le_mul_of_nonneg_left h2 (k_pos N).le]⟩

theorem poincare (z : ZMod N → ℂ) (hz : ∑ i, z i = 0) :
    dispersion (k N) * sqMass z ≤ cost 0 z := by
  apply cost_bound
  intro j hj
  have h : j ≠ 0 := by intro he; rw [he,dft_apply_zero,hz] at hj; contradiction
  rw [zero_add]
  exact sector_bound (k_pos N).le (angles h).1 (angles h).2

theorem flux_bound (a : ℝ) (ha : |a| ≤ k N / 2) (z : ZMod N → ℂ) :
    dispersion a * sqMass z ≤ cost a z := by
  apply cost_bound
  intro j _
  by_cases h : j = 0
  · simp [h,angle]
  · obtain ⟨hl,hr⟩ := angles h
    have he : dispersion a = dispersion |a| := by simp [dispersion, Real.cos_abs]
    rw [he]
    exact sector_bound (abs_nonneg _) (by linarith [neg_le_abs a]) (by linarith [le_abs_self a])

theorem plane_wave (N : ℕ) [NeZero N] :
    cost 0 (stdAddChar (N := N)) = dispersion (k N) * sqMass (stdAddChar (N := N)) := by
  rw [cost,sqMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cis_zero,one_mul,map_add_eq_mul,char_one,mul_comm,← sub_one_mul,norm_mul,mul_pow,
    phase_distance,dispersion]

end Cyclic
end LSM
