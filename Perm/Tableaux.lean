module

public import Perm.Rayleigh

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace LSM.Ring

variable {I : Type} [Fintype I] [DecidableEq I]

theorem mass_right (g : Sym I) (z : Wave I) : sqMass (right g z) = sqMass z :=
  Equiv.sum_comp (Equiv.mulRight g) (fun p => ‖z p‖^2)

theorem mass_left (g : Sym I) (z : Wave I) : sqMass (left g z) = sqMass z :=
  Equiv.sum_comp (Equiv.mulLeft g) (fun p => ‖z p‖^2)

theorem bond_nn (z : Wave I) (i j : I) : 0 ≤ bond z i j := div_nonneg (sqMass_nn _) (by norm_num)

theorem bond_swap (z : Wave I) (i j : I) : bond z i j = bond z j i := by
  rw [bond,bond,Equiv.swap_comm]

@[simp] theorem bond_self (z : Wave I) (i : I) : bond z i i = 0 := by
  have he : right (Equiv.swap i i) z = z := by
    funext p
    rw [right,Equiv.swap_self,show Equiv.refl I = (1:Sym I) from rfl,mul_one]
  rw [bond,he,sub_self,sqMass_zero,zero_div]

theorem bond_zero_iff (z : Wave I) (i j : I) :
    bond z i j = 0 ↔ right (Equiv.swap i j) z = z := by
  unfold bond
  constructor
  · intro h
    by_contra hn
    linarith [positive_mass (sub_ne_zero.mpr hn)]
  · intro h; rw [h,sub_self,sqMass_zero,zero_div]

omit [Fintype I] in
theorem commute (g : Sym I) (i j : I) :
    Equiv.swap (g i) (g j) * g = g * Equiv.swap i j := by
  ext x
  simp [Equiv.Perm.mul_apply,Equiv.swap_apply_def, g.injective.eq_iff,apply_ite g]

theorem H_right (c g : Sym I) (J ε : ℝ) (z : Wave I) :
    H c J ε (right g z) = H c J ε z := by
  have he (i j : I) : bond (right g z) (g i) (g j) = bond z i j := by
    have ht : right (Equiv.swap (g i) (g j)) (right g z) - right g z =
        right g (right (Equiv.swap i j) z - z) := by
      funext p
      simp only [right,Pi.sub_apply,mul_assoc,commute]
    rw [bond, ht,mass_right,bond]
  have hk : left c (right g z) - right g z = right g (left c z - z) := by
    funext p; simp [left,right,mul_assoc]
  rw [H,H,cycle,cycle,hk,mass_right,exchanges,exchanges]
  have ht : ∑ i, ∑ j, bond (right g z) i j = ∑ i, ∑ j, bond z i j := by
    symm
    exact Fintype.sum_equiv g _ _ fun i => Fintype.sum_equiv g _ _ fun j => (he i j).symm
  rw [ht]

theorem H_continuous (c : Sym I) (J ε : ℝ) : Continuous (H c J ε) := by
  unfold H cycle exchanges bond sqMass left right
  simp only [Pi.sub_apply]
  fun_prop

theorem H_smul (c : Sym I) (J ε : ℝ) (z : Wave I) (r : ℂ) :
    H c J ε (r • z) = ‖r‖^2 * H c J ε z := by
  have hw (i j : I) : bond (r • z) i j = ‖r‖^2 * bond z i j := by
    rw [bond,show right (Equiv.swap i j) (r • z) = r • right (Equiv.swap i j) z from rfl,
      ← smul_sub, sqMass_smul, bond,mul_div_assoc]
  rw [H,cycle,exchanges]
  simp only [hw,← Finset.mul_sum]
  rw [show left c (r • z) = r • left c z from rfl,← smul_sub,sqMass_smul,H,cycle,exchanges]
  ring

@[simp] theorem H_zero (c : Sym I) (J ε : ℝ) : H c J ε 0 = 0 := by
  simpa using H_smul c J ε 0 0

theorem H_para (c : Sym I) (J ε : ℝ) (x y : Wave I) :
    H c J ε (x+y) + H c J ε (x-y) = 2 * (H c J ε x + H c J ε y) := by
  have hb (i j : I) : bond (x+y) i j + bond (x-y) i j = 2 * (bond x i j + bond y i j) := by
    let g := Equiv.swap i j
    have h1 : right g (x+y) - (x+y) = (right g x - x) + (right g y - y) := by
      rw [show right g (x+y) = right g x + right g y from rfl]; abel
    have h2 : right g (x-y) - (x-y) = (right g x - x) - (right g y - y) := by
      rw [show right g (x-y) = right g x - right g y from rfl]; abel
    unfold bond
    rw [h1,h2,← add_div,mass_add_sub]
    ring
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => hb i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at he
  have h1 : left c (x+y) - (x+y) = (left c x - x) + (left c y - y) := by
    rw [show left c (x+y) = left c x + left c y from rfl]; abel
  have h2 : left c (x-y) - (x-y) = (left c x - x) - (left c y - y) := by
    rw [show left c (x-y) = left c x - left c y from rfl]; abel
  unfold H cycle exchanges
  rw [h1,h2]
  linear_combination J * mass_add_sub (left c x - x) (left c y - y) + ε / 2 * he

end LSM.Ring
