module

public import Perm.Perron

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable (H : Hopping V A) {p : V → ℝ}

def network (H : Hopping V A) (p : V → ℝ) (hp : ∀ i, 0 < p i) (hm : ∑ i, p i^2 = 1) :
    Net V A where
  u := H.u
  v := H.v
  w e := H.t e * p (H.u e) * p (H.v e)
  μ i := p i^2
  wpos e := mul_pos (mul_pos (H.pos e) (hp _)) (hp _)
  mpos i := pow_pos (hp i) _
  prob := hm
  connected := H.connected

omit [Nonempty V] [Fintype V] [Fintype A] in
theorem lift_onto (hp : ∀ i, 0 < p i) : Function.Surjective (lift p) := by
  intro x
  refine ⟨fun i => x i / p i,?_⟩
  funext i
  exact mul_div_cancel₀ _ (by exact_mod_cast (hp i).ne')

omit [Nonempty V] [Fintype V] [Fintype A] in
theorem lift_inj (hp : ∀ i, 0 < p i) : Function.Injective (lift p) := by
  intro z w h
  exact funext fun i => mul_left_cancel₀ (show (p i:ℂ) ≠ 0 by exact_mod_cast (hp i).ne') (congrFun h i)

omit [Nonempty V] in
theorem mass_lift (hp : ∀ i, 0 < p i) (hm : ∑ i, p i^2 = 1) (z : V → ℂ) :
    sqMass (lift p z) = mass (network H p hp hm) z := by
  simp [sqMass,lift,mass,network,mul_pow]

theorem norm_phase (a : ℝ) (x y : ℂ) :
    ‖cis a * y - x‖^2 = ‖y‖^2 + ‖x‖^2 - 2 * (conj x * (cis a * y)).re := by
  rw [norm_sub_sq (𝕜 := ℂ),norm_mul,cis_norm,one_mul,inner_re_symm]
  change ‖y‖^2 - 2 * ((cis a * y) * conj x).re + ‖x‖^2 = _
  rw [mul_comm _ (conj x)]
  ring

omit [Nonempty V] in
theorem transform (hp : ∀ i, 0 < p i) (hm : ∑ i, p i^2 = 1) (hs : ∀ q, bil H p q = 0)
    (d : A → ℝ) (a : ℝ) (z : V → ℂ) :
    energy H d a (lift p z) - E₀ H * sqMass (lift p z) =
      form (network H p hp hm) d a z := by
  let q := fun i => p i * ‖z i‖^2
  have he (e : A) :
      (conj (lift p z (H.u e)) * (cis (a*d e) * lift p z (H.v e))).re =
      (p (H.u e) * p (H.v e)) * (conj (z (H.u e)) * (cis (a*d e) * z (H.v e))).re := by
    unfold lift
    rw [map_mul,Complex.conj_ofReal]
    rw [show (p (H.u e):ℂ) * conj (z (H.u e)) * (cis (a*d e) *
        ((p (H.v e):ℂ) * z (H.v e))) =
        ((p (H.u e):ℂ)*p (H.v e)) * (conj (z (H.u e)) * (cis (a*d e) * z (H.v e))) by ring,
        ← Complex.ofReal_mul,Complex.re_ofReal_mul]
  have hd : (∑ i, H.D i * ‖lift p z i‖^2) - E₀ H * sqMass (lift p z) =
      ∑ i, (H.D i - E₀ H) * p i * q i := by
    rw [sqMass,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [lift,q,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hu := sub_eq_zero.mp (show _ - _ = 0 from hs q)
  rw [energy,sub_right_comm,hd,hu,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [he,diff,norm_phase]
  simp only [network,q]
  ring

end LSM.Raw
