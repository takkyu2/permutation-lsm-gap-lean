module

public import Perm.Compression

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

theorem potential (z : Vec) : sqMass (R z) ≤ interaction z := by
  refine Finset.sum_le_sum fun x _ => ?_
  rw [R,clear]
  split
  · simp [*]
  · next h =>
    have hp : (1:ℝ) ≤ hits x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact le_mul_of_one_le_left (sq_nonneg _) hp

theorem hopping_sum (u : Row) (v : Vec) :
    dot (write u + R v) (adj (write u + R v)) =
      dot (write u) (adj (write u)) + 2 * dot (B u) (R v) + dot (R v) (adj (R v)) := by
  have h : dot (write u) (adj (R v)) = dot (B u) (R v) := by
    rw [adj_symm,B,← R_self,RR]
  rw [adj_add,add_dot,dot_add,dot_add,dot_symm (R v) (adj (write u)),← adj_symm,h]
  ring

theorem elim_collision (z : Vec) :
    -2 * sqMass (read z) + 9/100 * sqMass (rem (read z)) - sqMass (B (read z))/992
      ≤ H 1000 z := by
  have he := hopping_sum (read z) z
  rw [← split_vec] at he
  rw [H,he]
  linarith only [kinetic_bound (read z),cross (B (read z)) (R z),potential z,
    (abs_le.mp (degree (R z))).2]

theorem not_flat {a : ℝ} (ha : a = 2 ∨ a = -6) {z : Vec} (hz : eig a z) :
    (-197/100) * sqMass z ≤ H 1000 z := by
  have h := elim_collision z
  have he := vanish (projected (read z)) (central_part (central_read hz)) ha
  rw [rem,he,sub_zero] at h
  rw [split_mass]
  linarith only [h,B_bound (read z),sqMass_nn (read z),sqMass_nn (R z)]

theorem pair_lower {z : Vec} (hz : eig 0 z) :
    (-20059/10000) * sqMass z ≤ H 1000 z := by
  have h := elim_collision z
  have he := row_B (central_read hz) rfl
  rw [row_mass (read z)] at h
  rw [split_mass,row_mass]
  linarith only [h,he,sqMass_nn (part (read z)),sqMass_nn (rem (read z)),sqMass_nn (R z)]

theorem energy_lower (z : Vec) : -8 * sqMass z ≤ H 1000 z := by
  unfold H
  linarith only [potential z,sqMass_nn (R z),(abs_le.mp (degree z)).2]

theorem minimize {P : Vec → Prop} {z : Vec} (h : P z) (hz : z ≠ 0) :
    bottom sqMass (H 1000) P ≤ H 1000 z / sqMass z := by
  refine csInf_le ⟨-8,?_⟩ ⟨z,h,positive_mass hz,rfl⟩
  rintro _ ⟨y,_,hy,rfl⟩
  exact (le_div_iff₀ hy).mpr (energy_lower y)

theorem V_flat (u : Row) : interaction (write u) = 0 := by
  unfold interaction
  apply Finset.sum_eq_zero
  intro x _
  by_cases h : clear x
  · unfold clear at h; simp [h]
  · simp [write_off u h]

def trial3 (u : Row) := write u + ((1/1000:ℝ) • B u)

theorem R_trial3 (u : Row) : R (trial3 u) = (1/1000:ℝ) • B u := by
  funext x
  by_cases h : clear x <;> simp [trial3,B,R,h,write_off]

theorem mass_trial (u : Row) :
    sqMass (trial3 u) = sqMass u + (1/1000:ℝ)^2 * sqMass (B u) := by
  have h : dot (write u) (B u) = 0 := cross_R u _
  rw [trial3,norm_plus,dot_scale,norm_scale,write_norm,h]
  ring

theorem V_trial (u : Row) :
    interaction (trial3 u) = (1/1000:ℝ)^2 * sqMass (B u) := by
  rw [← B_interaction,interaction,interaction,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : clear x
  · unfold clear at h; simp [h]
  · rw [trial3,Pi.add_apply,write_off u h,zero_add,Pi.smul_apply,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs]
    ring

theorem third_upper {u : Row} (hu : flat u) (hc : central (-2) u) (h0 : u ≠ 0) :
    H 1000 (trial3 u) < (-2006/1000) * sqMass (trial3 u) := by
  have hb := compressed hu hc (by norm_num)
  have he := hopping_sum u (trial3 u)
  rw [kinetic_flat hu,R_trial3,show write u + (1/1000:ℝ) • B u = trial3 u from rfl,
    dot_scale,dot_self] at he
  have hh := (abs_le.mp (degree ((1/1000:ℝ) • B u))).1
  rw [norm_scale] at hh
  rw [H,V_trial,mass_trial]
  linarith only [hb,he,hh,positive_mass h0]

end LSM.BH
