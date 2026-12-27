module

public import Perm.Dot

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.BH

open Function

def frame (h : Site) (s : G) : Sym X := s.symm.arrowCongr (Equiv.addLeft h)
def rev : Sym D := Equiv.prodCongr (Equiv.refl _) (Equiv.boolNot)

theorem frame_val (h : Site) (s : G) (x : X) (i : I) : frame h s x i = h + x (s i) := rfl

theorem frame_zero (s : G) (x : X) : frame 0 s x = x ∘ s := by
  funext i
  rw [frame_val,zero_add]; rfl

theorem step_rev (d : D) (x : X) : step (rev d) (step d x) = x := by
  rcases d with ⟨i,b⟩
  cases b <;> simp [rev,step]

def shift (d : D) : Sym X where
  toFun := step d
  invFun := step (rev d)
  left_inv := step_rev d
  right_inv x := by
    have he : rev (rev d) = d := by rcases d with ⟨i,b⟩; cases b <;> rfl
    simpa only [he] using step_rev (rev d) x

theorem adj_sum (z : Vec) : adj z = ∑ d, z ∘ shift d := by
  funext x
  rw [Finset.sum_apply]
  rfl

theorem adj_add (z w : Vec) : adj (z+w) = adj z + adj w := by
  funext x
  simp [adj,Finset.sum_add_distrib]

theorem adj_scale (c : ℝ) (z : Vec) : adj (c • z) = c • adj z := by
  funext x
  simp [adj,Finset.smul_sum]

theorem adj_symm (z w : Vec) : dot z (adj w) = dot (adj z) w := by
  rw [adj_sum,adj_sum,dot_symm (∑ _, _),dot_sum,dot_sum]
  refine Fintype.sum_equiv rev _ _ fun d => ?_
  have h : (z ∘ shift (rev d)) ∘ shift d = z := by
    funext x; exact congrArg z (step_rev d x)
  rw [dot_symm w,← dot_isometry _ w (shift d),h]

theorem degree (z : Vec) : |dot z (adj z)| ≤ 8 * sqMass z := by
  rw [adj_sum,dot_sum]
  have he (d : D) : |dot z (z ∘ shift d)| ≤ sqMass z := by
    have h := dot_bound z (z ∘ shift d)
    have hn := sqMass_nn (z + z ∘ shift d)
    rw [norm_plus,norm_isometry] at hn
    rw [norm_isometry] at h
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun d _ => he d).trans ?_)
  simp [D,I]

theorem adj_cov (h : Site) (s : G) (z : Vec) (x : X) :
    adj z (frame h s x) = adj (z ∘ frame h s) x := by
  refine Fintype.sum_equiv (Equiv.prodCongr s (Equiv.refl _)) _ _ fun d => ?_
  apply congrArg z
  funext j
  change step d (frame h s x) j = frame h s (step (s d.1,d.2) x) j
  simp only [step,update_apply,frame_val,s.apply_eq_iff_eq,add_assoc]
  split_ifs with hh <;> simp [*]

theorem adj_label (s : G) (z : Vec) (x : X) :
    adj z (x ∘ s) = adj (fun y => z (y ∘ s)) x := by
  simpa only [frame_zero,show z ∘ frame 0 s = fun y => z (y ∘ s) by
    funext y; rw [comp_apply,frame_zero]] using adj_cov 0 s z x

theorem K_adj (z : Vec) : K (adj z) = adj (K z) := by
  funext x
  unfold K
  simp_rw [adj_label]
  simp only [adj]
  rw [Finset.sum_comm]

theorem eig_adj {a : ℝ} {z : Vec} (hz : eig a z) : eig a (adj z) := by
  intro x
  rw [K_adj]
  simp only [adj,hz _,Finset.mul_sum]

end LSM.BH
