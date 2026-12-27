module

public import Perm.SeatGap

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Cyclic

variable {N : ℕ} [NeZero N]

theorem sector_strict {r t : ℝ} (hp : 0 ≤ r) (hl : r < t) (hr : t < 2 * Real.pi - r) :
    dispersion r < dispersion t := by
  unfold dispersion
  by_cases h : t ≤ Real.pi
  · linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hp h hl]
  · have he := Real.cos_lt_cos_of_nonneg_of_le_pi hp
      (show 2 * Real.pi - t ≤ Real.pi by linarith) (show r < 2 * Real.pi - t by linarith)
    rw [Real.cos_two_pi_sub] at he
    linarith

theorem flux_strict {a : ℝ} (ha : |a| < k N / 2) {j : ZMod N} (h : j ≠ 0) :
    dispersion a < dispersion (a + angle j) := by
  obtain ⟨hl,hr⟩ := angles h
  have he : dispersion a = dispersion |a| := by simp [dispersion, Real.cos_abs]
  rw [he]
  exact sector_strict (abs_nonneg _) (by linarith [neg_le_abs a]) (by linarith [le_abs_self a])

theorem flux_unique {a : ℝ} (ha : |a| < k N / 2) (z : ZMod N → ℂ)
    (he : cost a z = dispersion a * sqMass z) (j : ZMod N) : z j = z 0 := by
  let t := fun r => (dispersion (a + angle r) - dispersion a) * ‖ZMod.dft z r‖^2
  have ht (r : ZMod N) : 0 ≤ t r := by
    by_cases h : r = 0
    · simp [h,t,angle]
    · exact mul_nonneg (sub_pos.mpr (flux_strict ha h)).le (sq_nonneg _)
  have h0 : ∑ r, t r = 0 := by
    simp only [t,sub_mul,Finset.sum_sub_distrib,← diagonal,← Finset.mul_sum]
    change _ - dispersion a * sqMass (ZMod.dft z) = 0
    rw [parseval,he]
    ring
  have hd (r : ZMod N) (h : r ≠ 0) : ZMod.dft z r = 0 := by
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => ht r)).mp h0 r (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (mul_eq_zero.mp hv |>.resolve_left
      (sub_pos.mpr (flux_strict ha h)).ne'))
  have hc (i : ZMod N) : (N:ℂ) * z i = ZMod.dft z 0 := by
    have hh := congrFun (ZMod.dft_dft z) (-i)
    rw [neg_neg,smul_eq_mul,ZMod.dft_apply,Finset.sum_eq_single 0] at hh
    · simpa [AddChar.map_zero_eq_one] using hh.symm
    · intro r _ h
      rw [hd r h,smul_zero]
    · simp
  exact mul_left_cancel₀ (show (N:ℂ) ≠ 0 by exact_mod_cast NeZero.ne N)
    ((hc j).trans (hc 0).symm)

end LSM.Cyclic

namespace LSM.Seat
variable {N L : ℕ} [NeZero N] [NeZero L]
variable {J v a : ℝ} {i : ZMod N}

theorem rotation_bound (ha : |a| ≤ k L / 2) (x : Vec N L) :
    dispersion a * sqMass x ≤ rotation a x := by
  rw [rotation,sqMass,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ (α := ZMod L)),Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => Cyclic.flux_bound a ha (fun h => x (h,p))

theorem exchange_nn (i : ZMod N) (a : ℝ) (x : Vec N L) : 0 ≤ exchange i a x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

omit [NeZero N] in
theorem omega_unit (i : ZMod N) (a : ℝ) (z : Space N L) : ‖Ω L i a z‖ = 1 := cis_norm _

theorem omega_energy (i : ZMod N) (J v a : ℝ) :
    H i J v a (Ω L i a) = v * dispersion a * sqMass (Ω L i a) := by
  have he : exchange i a (Ω L i a) = 0 := by
    have ht (n : ℕ) (z : Space N L) :
        cis (a*(r i (slide n z)-r i z)) * Ω L i a (slide n z) - Ω L i a z = 0 := by
      rw [Ω,Ω,← cis_add,show a*(r i (slide n z)-r i z) + a * -r i (slide n z) = a * -r i z
        by ring,sub_self]
    simp [exchange,ht]
  have hr : rotation a (Ω L i a) = dispersion a * sqMass (Ω L i a) := by
    rw [rotation,sqMass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [show Ω L i a (shift z) = Ω L i a z from rfl,← sub_one_mul,norm_mul,mul_pow,
      phase_distance,dispersion]
  rw [H,he,hr]; ring

theorem ground_band (i : ZMod N) (hj : 0 ≤ J) (hv : 0 ≤ v) (ha : |a| ≤ k L / 2) :
    E L i J v a = v * dispersion a := by
  have hn : 0 < sqMass (Ω L i a) := by
    apply positive_mass
    intro h
    have ht := omega_unit i a (0,(1:P N)) (L := L)
    simp [h] at ht
  apply le_antisymm
  · refine (trial (P := fun _ => True) (H_nn i hj hv a) trivial hn).trans ?_
    exact (div_le_iff₀ hn).mpr (omega_energy i J v a).le
  · apply lower ⟨_,trivial,hn⟩
    intro x _ _
    rw [H,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (rotation_bound ha x) hv).trans
      (le_add_of_nonneg_left (mul_nonneg hj (exchange_nn i a x)))

theorem exact_curvature (i : ZMod N) (L : ℕ) [NeZero L] (hj : 0 ≤ J) (hv : 0 ≤ v) :
    deriv (deriv (E L i J v)) 0 = 2 * v := by
  have h : E L i J v =ᶠ[𝓝 0] fun a => v * (2 * (1 - Real.cos a)) := by
    have ha : ∀ᶠ a : ℝ in 𝓝 0, |a| < k L / 2 :=
      continuousAt_id.abs.eventually (gt_mem_nhds (by simpa using half_pos (Cyclic.k_pos L)))
    exact ha.mono fun _ ht => ground_band i hj hv ht.le
  have hd : deriv (fun a => v * (2 * (1 - Real.cos a))) = fun a => v * (2 * Real.sin a) := by
    funext a
    simp
  rw [h.deriv.deriv_eq,hd,(((Real.hasDerivAt_sin (0:ℝ)).const_mul 2).const_mul v).deriv]
  rw [Real.cos_zero]; ring

end LSM.Seat
