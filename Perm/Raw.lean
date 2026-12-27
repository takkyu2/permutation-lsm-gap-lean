module

public import Perm.Rayleigh
public import Perm.Dressed

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable (H : Hopping V A)

def bil (p q : V → ℝ) :=
  (∑ i, (H.D i - E₀ H) * p i * q i) -
  ∑ e, H.t e * (p (H.u e) * q (H.v e) + p (H.v e) * q (H.u e))

omit [Nonempty V] in
theorem energy_cont (a : ℝ) (d : A → ℝ) : Continuous (energy H d a) := by
  unfold energy
  fun_prop

omit [Nonempty V] in
theorem energy_scale (d : A → ℝ) (a : ℝ) (z : V → ℂ) (c : ℂ) :
    energy H d a (c • z) = ‖c‖^2 * energy H d a z := by
  rw [energy,energy,mul_sub,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply,norm_smul,mul_pow]
    ring
  · apply Finset.sum_congr rfl
    intro e _
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    rw [show conj c * conj (z (H.u e)) * (cis (a*d e) * (c * z (H.v e))) =
      (conj c * c) * (conj (z (H.u e)) * (cis (a*d e) * z (H.v e))) by ring,
      conj_sq,Complex.re_ofReal_mul]
    ring

theorem least (d : A → ℝ) (a : ℝ) :
    (∀ z, E H d a * sqMass z ≤ energy H d a z) ∧
    ∃ z, sqMass z = 1 ∧ energy H d a z = E H d a := by
  obtain ⟨x,_,hx,he,hb⟩ := least_attains ⊤ (energy_cont H a d) (energy_scale H d a)
    ⟨1,Submodule.mem_top,one_ne_zero⟩
  have h : bottom sqMass (energy H d a) (fun z => z ∈ (⊤ : Submodule ℂ (V → ℂ))) =
      E H d a := by simp [E]
  rw [h] at he hb
  let c : ℂ := (Real.sqrt (sqMass x) : ℂ)⁻¹
  have hn := positive_mass hx
  have hs : ‖c‖^2 * sqMass x = 1 := by
    simp only [c,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,
      Real.sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']
  refine ⟨fun z => hb z Submodule.mem_top,c • x,(sqMass_smul _ _).trans hs,?_⟩
  rw [energy_scale,he,mul_left_comm,hs,mul_one]

omit [Nonempty V] in
theorem amp_mass (p : V → ℝ) : sqMass (amp p) = ∑ i, (p i)^2 := by
  simp [sqMass,amp]

omit [Nonempty V] in
theorem amp_energy (p : V → ℝ) :
    energy H 0 0 (amp p) = (∑ i, H.D i * (p i)^2) -
      ∑ e, 2*H.t e * (p (H.u e)*p (H.v e)) := by
  simp [energy,amp]

omit [Nonempty V] in
theorem abs_bound (z : V → ℂ) :
    energy H 0 0 (amp fun i => ‖z i‖) ≤ energy H 0 0 z := by
  rw [amp_energy,energy]
  refine sub_le_sub_left (Finset.sum_le_sum ?_) _
  intro e _
  apply mul_le_mul_of_nonneg_left _ (mul_pos (by norm_num) (H.pos e)).le
  rw [zero_mul,cis_zero,one_mul]
  exact (Complex.re_le_norm _).trans (le_of_eq (by rw [norm_mul,RCLike.norm_conj]))

theorem nonnegative_ground :
    ∃ p, (∀ i, 0 ≤ p i) ∧ (∑ i, (p i)^2) = 1 ∧ energy H 0 0 (amp p) = E₀ H := by
  obtain ⟨hb,z,hz,he⟩ := least H 0 0
  refine ⟨fun i => ‖z i‖,fun _ => norm_nonneg _,hz,le_antisymm
    ((abs_bound H z).trans he.le) ?_⟩
  have hh := hb (amp fun i => ‖z i‖)
  rw [amp_mass,show ∑ i, ‖z i‖^2 = 1 from hz,mul_one] at hh
  exact hh

end LSM.Raw
