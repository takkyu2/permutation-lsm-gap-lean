module

public import Perm.Transform

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Raw

variable {V A : Type} [Fintype V] [Fintype A] [Nonempty V]

variable (H : Hopping V A) {p : V → ℝ}
variable (hp : ∀ i, 0 < p i) (hm : ∑ i, p i^2 = 1) (hs : ∀ q, bil H p q = 0)
variable (d : A → ℝ)

theorem bottom_trial (a : ℝ) {P : (V → ℂ) → Prop} {z : V → ℂ}
    (hz : P z) (hz' : 0 < sqMass z) : bottom sqMass (energy H d a) P ≤ energy H d a z / sqMass z := by
  refine csInf_le ⟨E H d a,?_⟩ ⟨z,hz,hz',rfl⟩
  rintro _ ⟨y,_,hy,rfl⟩
  exact (le_div_iff₀ hy).mpr ((least H d a).1 y)

include hp hm hs

theorem E_eq (a : ℝ) :
    E H d a = E₀ H + band (network H p hp hm) d a := by
  let G := network H p hp hm
  apply le_antisymm
  · apply sub_le_iff_le_add'.mp
    apply lower ⟨1,trivial,by simp⟩
    intro z _ _
    have ht := (least H d a).1 (lift p z)
    have he := transform H hp hm hs d a z
    rw [mass_lift H hp hm] at ht he
    linarith
  · obtain ⟨x,hx,he⟩ := (least H d a).2
    obtain ⟨z,rfl⟩ := lift_onto hp x
    have ht := band_trial G d a z
    have hv := transform H hp hm hs d a z
    rw [hx,he,mul_one] at hv
    rw [mass_lift H hp hm] at hx
    rw [show mass G z = 1 from hx,mul_one] at ht
    exact add_le_of_le_sub_left (by rw [hv]; exact ht)

theorem bend_eq : bend H d = curvature (network H p hp hm) d := by
  rw [bend,curvature,show E H d = fun a => E₀ H + band (network H p hp hm) d a from
    funext (E_eq H hp hm hs d)]
  rw [deriv_const_add']

theorem physical_smooth : ContDiffAt ℝ 2 (E H d) 0 := by
  rw [show E H d = fun a => E₀ H + band (network H p hp hm) d a from
    funext (E_eq H hp hm hs d)]
  exact contDiffAt_const.add (smooth_band _ _).1

theorem gap_trial {P : (V → ℂ) → Prop} (z : V → ℂ) (hz : P (lift p z))
    (hn : 0 < mass (network H p hp hm) z) :
    energyGap H P * mass (network H p hp hm) z ≤ plain (network H p hp hm) z := by
  have hn' : 0 < sqMass (lift p z) := by rwa [mass_lift H hp hm]
  have he := (le_div_iff₀ hn').mp (bottom_trial H 0 0 hz hn')
  have hh := transform H hp hm hs 0 0 z
  rw [mass_lift H hp hm] at he hh
  rw [form_zero] at hh
  rw [energyGap,sub_mul,← hh]
  linarith only [he]

theorem simple (z : V → ℂ) (hz : energy H 0 0 z = E₀ H * sqMass z) :
    ∃ c : ℂ, z = c • amp p := by
  obtain ⟨w,rfl⟩ := lift_onto hp z
  have he := transform H hp hm hs 0 0 w
  rw [hz,sub_self,form_zero] at he
  obtain ⟨i⟩ := ‹Nonempty V›
  refine ⟨w i,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,amp,lift,form_kernel _ he.symm j i,mul_comm]

end LSM.Raw
