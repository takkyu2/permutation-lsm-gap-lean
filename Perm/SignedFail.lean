module

public import Perm.Signed

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Signed

open Cyclic ZMod AddChar
variable {N : ℕ} [NeZero N]

theorem flat_curvature (hn : 3 ≤ N) :
    ContDiffAt ℝ 2 (E N) 0 ∧ E N 0 = 0 ∧ deriv (deriv (E N)) 0 = 0 := by
  have he := neighborhood hn
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ he,?_,?_⟩
  · simp only [symbol,dispersion]
    fun_prop
  · rw [he.eq_of_nhds]
    simp [symbol,dispersion]
  · have hd : deriv (fun a => symbol N a 0) = fun a =>
        2 * Real.sin a - loss N * (2 * (Real.sin (a*back N) * back N)) := by
      funext a
      simp only [symbol,dispersion,add_zero]
      have h0 := (hasDerivAt_id' a).mul_const (back N)
      have h1 := ((Real.hasDerivAt_cos a).const_sub 1).const_mul 2
      have h2 := (((h0.cos).const_sub 1).const_mul 2).const_mul (loss N)
      refine (h1.sub h2).deriv.trans ?_
      ring
    have h0 := (hasDerivAt_id' (0:ℝ)).mul_const (back N)
    have h1 := (Real.hasDerivAt_sin (0:ℝ)).const_mul 2
    have h2 := ((h0.sin.mul_const (back N)).const_mul 2).const_mul (loss N)
    rw [he.deriv.deriv_eq,hd]
    refine (h1.sub h2).deriv.trans ?_
    rw [zero_mul,Real.cos_zero,loss]
    have h : (3:ℝ) ≤ N := by exact_mod_cast hn
    have hb : back N ≠ 0 := by unfold back; linarith
    field_simp
    ring

theorem resolved (hn : 3 ≤ N) :
    0 < loss N ∧ 0 < 1-loss N ∧
    (∀ z : ZMod N → ℂ, H 0 z = (1-loss N) * Cyclic.cost 0 z) ∧
    ContDiffAt ℝ 2 (E N) 0 ∧ E N 0 = 0 ∧ deriv (deriv (E N)) 0 = 0 ∧
    gap N = (1-loss N) * dispersion (k N) ∧ 0 < gap N := by
  have hj (z : ZMod N → ℂ) : H 0 z = (1-loss N) * Cyclic.cost 0 z := by
    rw [H,zero_mul,sub_mul,one_mul]
  have he (z : ZMod N → ℂ) (hz : ∀ x, z (x+1) = cis (k N) * z x) :
      H 0 z = (1-loss N) * dispersion (k N) * sqMass z := by
    rw [hj,mul_assoc]
    congr 1
    rw [Cyclic.cost,sqMass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [cis_zero,one_mul,hz,← sub_one_mul,norm_mul,mul_pow,phase_distance,dispersion]
  let f := stdAddChar (N := N)
  have hf (x : ZMod N) : f (x+1) = cis (k N) * f x := by
    rw [map_add_eq_mul,char_one,mul_comm]
  have hv : 0 < sqMass f := positive_mass (by
    intro h; have hx := congrFun h 0; simp [f] at hx)
  have hc : gap N = (1-loss N) * dispersion (k N) := by
    apply le_antisymm
    · have ht (z : ZMod N → ℂ) : 0 ≤ H 0 z := by
        rw [hj]
        exact mul_nonneg (signs hn).2.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact (trial ht hf hv).trans (by rw [he f hf,mul_div_cancel_right₀ _ hv.ne'])
    · exact lower ⟨f,hf,hv⟩ fun x hx _ => (he x hx).ge
  obtain ⟨h1,h2,h3⟩ := flat_curvature hn
  refine ⟨(signs hn).1,(signs hn).2,hj,h1,h2,h3,hc,?_⟩
  rw [hc]
  apply mul_pos (signs hn).2
  have h : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hp := Real.pi_pos
  have hk : k N < 2 * Real.pi := by
    rw [k,div_lt_iff₀ (by linarith : (0:ℝ)<N)]
    nlinarith
  have ht := sector_strict (le_refl 0) (k_pos N) (by simpa using hk)
  simpa [dispersion] using ht

end LSM.Signed
