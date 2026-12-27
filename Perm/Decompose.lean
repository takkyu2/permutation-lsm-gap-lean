module

public import Perm.Young4

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

def Vop (z : Vec) (x : X) := (hits x:ℂ) * z x
def op (U : ℝ) (z : Vec) := U • Vop z - adj z

theorem dot_V (z w : Vec) : dot z (Vop w) = dot (Vop z) w := by
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Vop,map_mul,map_natCast,mul_assoc,mul_left_comm]

theorem dot_op (U : ℝ) (z w : Vec) : dot z (op U w) = dot (op U z) w := by
  rw [op,op,dot_sub,sub_dot,dot_scale,scale_dot,dot_V,adj_symm]

theorem H_dot (U : ℝ) (z : Vec) : H U z = dot z (op U z) := by
  have hv : dot z (Vop z) = interaction z := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Vop,mul_comm _ (z x),← mul_assoc,mul_comm (conj _), Complex.mul_conj,
      ← Complex.sq_norm,mul_comm,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [H,op,dot_sub,dot_scale,hv]

theorem eig_op {a : ℝ} {z : Vec} (hz : eig a z) (U : ℝ) : eig a (op U z) := by
  intro x
  have he : K (op U z) x = U * ((hits x : ℂ) * K z x) - K (adj z) x := by
    simp only [op,K,Pi.sub_apply,Pi.smul_apply,Complex.real_smul,Vop,hits_label,
      Finset.sum_sub_distrib,Finset.mul_sum]
  rw [he,hz,eig_adj hz,op,Pi.sub_apply,Pi.smul_apply,Vop,Complex.real_smul]
  ring

theorem dot_K (u v : Vec) : dot u (K v) = dot (K u) v := by
  have he (z : Vec) : K z = ∑ j, z ∘ frame 0 (tr j) := by
    funext x
    simp only [Finset.sum_apply,comp_apply,frame_zero,K]
  rw [he,he,dot_sum,dot_symm (∑ _, _),dot_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh : (u ∘ frame 0 (tr j)) ∘ frame 0 (tr j) = u := by
    funext x
    rw [comp_apply,comp_apply,frame_zero,frame_zero,
      show (x ∘ tr j) ∘ tr j = x ∘ (tr j * tr j) from rfl,tr_tr]
    rfl
  rw [dot_symm v,← dot_isometry _ v (frame 0 (tr j)),hh]

theorem orth {a b : ℝ} {u v : Vec} (hu : eig a u) (hv : eig b v) (hne : a ≠ b) :
    dot u v = 0 := by
  have he {c : ℝ} {z : Vec} (h : eig c z) : K z = c • z :=
    funext fun x => (h x).trans Complex.real_smul.symm
  have hh := dot_K u v
  rw [he hu,he hv,dot_scale,scale_dot] at hh
  exact (mul_eq_zero.mp (show (a-b) * dot u v = 0 by rw [sub_mul,hh,sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

theorem distinct {i j : Fin 5} (h : i ≠ j) : (content i:ℝ) ≠ content j := by
  exact_mod_cast (show ∀ i j, i ≠ j → content i ≠ content j by decide) i j h

theorem extract (i : Fin 5) {u : Vec} (hu : eig (content i) u) (v : Vec) :
    dot u v = dot u (proj i v) := by
  conv_lhs => rw [← complete v,dot_sum]
  rw [Finset.sum_eq_single i]
  · intro j _ h; exact orth hu (proj_eig _ _) (distinct h.symm)
  · simp

theorem projection (i : Fin 5) (z : Vec) : eig (content i) z ↔ proj i z = z := by
  refine ⟨fun h => ?_,fun h => h ▸ proj_eig i z⟩
  by_contra hne
  have hh := positive_mass (sub_ne_zero.mpr hne)
  rw [norm_minus,← dot_self z,extract i h,dot_symm z,extract i (proj_eig i z),dot_self] at hh
  linarith

theorem split_dot (z w : Vec) :
    dot z w = ∑ j, dot (proj j z) (proj j w) := by
  conv_lhs => rw [← complete z,dot_symm,dot_sum]
  exact Finset.sum_congr rfl fun i _ => (dot_symm _ _).trans (extract i (proj_eig i z) w)

theorem norm_sectors (z : Vec) : sqMass z = ∑ j, sqMass (proj j z) := by
  simpa only [dot_self] using split_dot z z

theorem energy_sectors (U : ℝ) (z : Vec) : H U z = ∑ j, H U (proj j z) := by
  conv_lhs => rw [H_dot,← complete z, dot_symm,dot_sum,complete]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_symm, dot_op,extract i (eig_op (proj_eig i z) U),dot_symm,H_dot]

end LSM.BH
