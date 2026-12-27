module

public import Perm.Flux
public import Perm.Rayleigh

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Signed

open Cyclic ZMod AddChar
variable {N : ℕ} [NeZero N]

def symbol (N : ℕ) (a q : ℝ) :=
  dispersion (a+q) - loss N * dispersion (a * back N + q)

omit [NeZero N] in
theorem signs (hn : 3 ≤ N) : 0 < loss N ∧ 0 < 1-loss N := by
  have h : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hl : 1 < (back N)^2 := by unfold back; nlinarith
  rw [loss]
  exact ⟨one_div_pos.mpr (zero_lt_one.trans hl),
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans hl)).mpr hl)⟩

theorem nearby (hn : 3 ≤ N) :
    ∀ᶠ a in 𝓝 0, ∀ j : ZMod N, symbol N a 0 ≤ symbol N a (angle j) := by
  apply eventually_all.mpr
  intro j
  by_cases hj : j = 0
  · simp [hj,angle]
  have he : |(0:ℝ)| < k N / 2 := by rw [abs_zero];exact half_pos (k_pos _)
  have hh := flux_strict he hj
  rw [zero_add] at hh
  have hp : symbol N 0 0 < symbol N 0 (angle j) := by
    simp only [symbol,zero_mul,zero_add]
    linarith only [mul_pos (signs hn).2 (sub_pos.mpr hh)]
  have hc (q : ℝ) : Continuous (fun a => symbol N a q) := by
    unfold symbol dispersion
    fun_prop
  exact ((hc _).continuousAt.eventually_lt (hc _).continuousAt hp).mono fun _ h => h.le

theorem estimate (a : ℝ) (ha : ∀ j : ZMod N, symbol N a 0 ≤ symbol N a (angle j))
    (z : ZMod N → ℂ) : symbol N a 0 * sqMass z ≤ H a z := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  rw [mul_left_comm,← parseval,H,mul_sub,mul_left_comm (N:ℝ) (loss N),Cyclic.diagonal,Cyclic.diagonal,
    sqMass,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  exact (mul_le_mul_of_nonneg_right (ha j) (sq_nonneg _)).trans
    (le_of_eq (by rw [symbol,sub_mul,mul_assoc]))

theorem neighborhood (hn : 3 ≤ N) :
    E N =ᶠ[𝓝 0] fun a => symbol N a 0 := by
  filter_upwards [nearby hn] with a ha
  have hm := positive_mass (show (1 : ZMod N → ℂ) ≠ 0 from one_ne_zero)
  have he (r : ℝ) : Cyclic.cost r (1 : ZMod N → ℂ) = dispersion r * sqMass (1 : ZMod N → ℂ) := by
    simp [Cyclic.cost,sqMass,phase_distance,dispersion,mul_comm]
  have hx : H a (1 : ZMod N → ℂ) = symbol N a 0 * sqMass (1 : ZMod N → ℂ) := by
    rw [H,he,he,symbol,add_zero,add_zero];ring
  apply le_antisymm
  · unfold E bottom
    apply csInf_le
    · refine ⟨symbol N a 0,?_⟩
      rintro r ⟨z,_,hp,rfl⟩
      exact (le_div_iff₀ hp).mpr (estimate a ha z)
    · exact ⟨1,trivial,hm,by rw [hx,mul_div_cancel_right₀ _ hm.ne']⟩
  · exact lower ⟨1,trivial,hm⟩ fun z _ _ => estimate a ha z

end LSM.Signed
