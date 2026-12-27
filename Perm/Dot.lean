module

public import Perm.Bose

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

variable {Y : Type} [Fintype Y] (u v w : Y → ℂ)

theorem dot_symm : dot u v = dot v u := by
  simp only [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_self : dot u u = sqMass u := by
  simp only [dot,mul_comm (conj _), Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm,sqMass]

theorem dot_add : dot u (v+w) = dot u v + dot u w := by
  simp [dot,mul_add,Finset.sum_add_distrib]

theorem add_dot : dot (u+v) w = dot u w + dot v w := by
  rw [dot_symm,dot_add,dot_symm w,dot_symm w]

theorem dot_sub : dot u (v-w) = dot u v - dot u w := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

theorem sub_dot : dot (u-v) w = dot u w - dot v w := by
  rw [dot_symm,dot_sub,dot_symm w,dot_symm w]

theorem dot_scale (c : ℝ) : dot u (c • v) = c * dot u v := by
  simp only [dot,Pi.smul_apply,Complex.real_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm,Complex.re_ofReal_mul]

theorem scale_dot (c : ℝ) : dot (c • u) v = c * dot u v := by
  rw [dot_symm,dot_scale,dot_symm]

theorem dot_sum {B : Type} [Fintype B] (z : B → Y → ℂ) :
    dot u (∑ i, z i) = ∑ i, dot u (z i) := by
  simp only [dot,Finset.sum_apply,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]

theorem dot_isometry (s : Sym Y) : dot (u ∘ s) (v ∘ s) = dot u v :=
  Equiv.sum_comp s (fun i => (conj (u i) * v i).re)

theorem dot_bound : 2 * dot u v ≤ sqMass u + sqMass v := by
  have h : 0 ≤ dot (u-v) (u-v) := by rw [dot_self]; exact sqMass_nn _
  rw [sub_dot,dot_sub,dot_sub,dot_self,dot_self,dot_symm v] at h
  linarith

theorem norm_plus : sqMass (u+v) = sqMass u + 2 * dot u v + sqMass v := by
  rw [← dot_self,add_dot,dot_add,dot_add,dot_self,dot_self,dot_symm v]
  ring

theorem norm_minus : sqMass (u-v) = sqMass u - 2 * dot u v + sqMass v := by
  rw [← dot_self,sub_dot,dot_sub,dot_sub,dot_self,dot_self,dot_symm v]
  ring

theorem norm_scale (c : ℝ) : sqMass (c • u) = c^2 * sqMass u := by
  rw [← dot_self,scale_dot,dot_scale,dot_self]
  ring

theorem norm_isometry (s : Sym Y) : sqMass (u ∘ s) = sqMass u :=
  Equiv.sum_comp s (fun i => ‖u i‖^2)

theorem cross : 2 * dot u v ≤ sqMass u / 992 + 992 * sqMass v := by
  have h := sqMass_nn (u - (992:ℝ) • v)
  rw [norm_minus,dot_scale,norm_scale] at h
  linarith

theorem mix : sqMass (u+v) ≤ 7/5 * sqMass u + 7/2 * sqMass v := by
  have h := sqMass_nn ((2:ℝ) • u - (5:ℝ) • v)
  rw [norm_minus,dot_scale,scale_dot,norm_scale,norm_scale] at h
  rw [norm_plus]
  linarith

end LSM.BH
